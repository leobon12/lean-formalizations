import PositiveQMetric.S18.O1LimCfg
import PositiveQMetric.S11.RecoverySingular
import PositiveQMetric.S17.Persistence
import PositiveQMetric.S17.B2_17

/-!
# O1-Pers, part 1: recovery of finitely many limiting routes in the approximants (QAUDIT-9 §N, N4.6)

S17's persistence (`WallCertificate.eventually_valid`, `S17/Persistence.lean:150`) takes the upper routes of the
approximants (`hstub`, `hnet`, `hmid`) as eventual hypotheses. This file proves them for a configuration sequence
`y k → yinf` (`O1CfgConv`) when the route endpoints are **finitely many rational points**:

* `o1pers_epiInput` — `O1CfgConv`'s epigraph clause is S12's `EpigraphConvergenceInput` (Lemma A.4,
  `epigraphCriterion_iff_LSCTendsto`).
* `o1pers_quantInput` — the quantitative rational-link recovery input for the `B`-coordinates, from
  `S11.quantitativeRationalLinkRecoveryInput_of_lsc` (singular approximants allowed); the per-metric premises
  (length metrics, bounded balls, rational density of the limit) are hypotheses on the configurations.
* `o1pers_route_eventually` — a limiting route between rational points, confined to an open set, with length
  strictly below a budget, is recovered in every late approximant with the same endpoints, the same confinement
  and length below the budget.
* `o1pers_routes_finite` — the same for finitely many pairs at once (one common tail).

Rational endpoints are what make the endpoints of the recovered routes *equal* to the limit's
(`QuantitativeRationalLinkRecoveryInput`'s last two clauses); at other points recovery only gives nearby endpoints.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology LQGMetric.MetricGeometry
open scoped ENNReal NNReal

namespace PositiveQMetric

open Assembly Interfaces

variable {d : ℕ}

/-- `O1CfgConv`'s epigraph clause is the epigraph convergence input of SV-12 (Lemma A.4). -/
theorem o1pers_epiInput {M : ℕ → LSCMetric (Space d)} {M' : LSCMetric (Space d)}
    (h : Tendsto (fun k => o1cfgEpi (M k)) atTop (𝓝 (o1cfgEpi M'))) :
    EpigraphConvergenceInput (fun k => (M k).toExtMetric) M'.toExtMetric := by
  have h1 := (Appendix.EpigraphFun.tendsto_iff_epiConverges).mp h
  exact (epigraphCriterion_iff_LSCTendsto _ _).mp h1

/-- `O1CfgConv`'s epigraph clause in S17's vocabulary (`metricEpigraph = o1cfgEpi`, definitionally). -/
theorem o1pers_metricEpi {M : ℕ → LSCMetric (Space d)} {M' : LSCMetric (Space d)}
    (h : Tendsto (fun k => o1cfgEpi (M k)) atTop (𝓝 (o1cfgEpi M'))) :
    Tendsto (fun k => S17.metricEpigraph (M k)) atTop (𝓝 (S17.metricEpigraph M')) := h

/-- **The recovery input for a configuration sequence** (`B`-coordinates; the same for `A`):
S11's quantitative rational-link recovery for possibly singular lsc approximants. -/
theorem o1pers_quantInput {M : ℕ → LSCMetric (Space d)} {M' : LSCMetric (Space d)}
    (hepi : Tendsto (fun k => o1cfgEpi (M k)) atTop (𝓝 (o1cfgEpi M')))
    (hrat : ∀ q q' : Fin d → ℚ, Tendsto (fun k => M k (HigherDimLFPP.ratPt q, HigherDimLFPP.ratPt q'))
      atTop (𝓝 (M' (HigherDimLFPP.ratPt q, HigherDimLFPP.ratPt q'))))
    (hLen : ∀ k, (M k).toExtMetric.IsLength)
    (hballs : ∀ k (x : Space d), Bornology.IsBounded {y : Space d | M k (y, x) ≤ 1})
    (hbounded : ∀ x : Space d, Bornology.IsBounded {y : Space d | M' (y, x) ≤ 1})
    (hdens : ∀ x : Space d, M'.toExtMetric.Nonsingular x → ∀ r : ℝ, 0 < r →
      ∀ θ : ℝ≥0∞, 0 < θ → ∃ q : Fin d → ℚ,
        dist (HigherDimLFPP.ratPt q) x < r ∧ M' (x, HigherDimLFPP.ratPt q) < θ) :
    S15.QuantitativeRationalLinkRecoveryInput (fun k => (M k).toExtMetric) M'.toExtMetric :=
  S11.quantitativeRationalLinkRecoveryInput_of_lsc M' M (o1pers_epiInput hepi) hLen hballs hbounded
    hdens hrat

/-- A path of the metric space `E.Space` read as a curve of `Space d` on `[0, 1]`, with its length. -/
theorem o1pers_curve_of_path (E : ExtMetric (Space d)) {x y : Space d} (γ : Path (E.pt x) (E.pt y)) :
    E.IsCurve (fun t => E.val (γ.extend t)) 0 1 ∧
      E.len (fun t => E.val (γ.extend t)) 0 1 = pathLength γ ∧
      (fun t => E.val (γ.extend t)) 0 = x ∧ (fun t => E.val (γ.extend t)) 1 = y := by
  refine ⟨⟨zero_le_one, ?_⟩, rfl, ?_, ?_⟩
  · exact γ.continuous_extend.continuousOn
  · show E.val (γ.extend 0) = x
    rw [Path.extend_zero]; rfl
  · show E.val (γ.extend 1) = y
    rw [Path.extend_one]; rfl

/-- A compact subset of an open set of `Space d` has a uniform ball margin inside it. -/
theorem o1pers_ball_margin {K O : Set (Space d)} (hK : IsCompact K) (hO : IsOpen O) (hKO : K ⊆ O) :
    ∃ a : ℝ, 0 < a ∧ ∀ x ∈ K, Metric.ball x a ⊆ O := by
  obtain ⟨δ, hδ, hsub⟩ := hK.exists_thickening_subset_open hO hKO
  refine ⟨δ, hδ, fun x hx z hz => hsub ?_⟩
  exact Metric.mem_thickening_iff.mpr ⟨x, hx, Metric.mem_ball.mp hz⟩

/-- **One limiting route persists** (SV-17.8 for one edge with rational endpoints): a path of the limit between
rational points, with values in an open set `O`, of length `< L`, gives in every late approximant a path with
the same endpoints, values in `O` and length `≤ L`. Constant limiting paths are handled by `Path.refl`. -/
theorem o1pers_route_eventually {En : ℕ → ExtMetric (Space d)} {E : ExtMetric (Space d)}
    (hval : Continuous E.val) (hquant : S15.QuantitativeRationalLinkRecoveryInput En E)
    (p q : Fin d → ℚ) {O : Set (Space d)} (hO : IsOpen O)
    (γ : Path (E.pt (HigherDimLFPP.ratPt p)) (E.pt (HigherDimLFPP.ratPt q)))
    (hγO : ∀ t, E.val (γ t) ∈ O) {L : ℝ≥0∞} (hγL : pathLength γ < L) :
    ∀ᶠ n in atTop, ∃ η : Path ((En n).pt (HigherDimLFPP.ratPt p)) ((En n).pt (HigherDimLFPP.ratPt q)),
      (∀ t, (En n).val (η t) ∈ O) ∧ pathLength η ≤ L := by
  classical
  set P : ℝ → Space d := fun t => E.val (γ.extend t) with hPdef
  obtain ⟨hPc, hPlen, hP0, hP1⟩ := o1pers_curve_of_path E γ
  have hPO : MapsTo P (Icc 0 1) O := fun t _ => by
    show E.val (γ.extend t) ∈ O
    rw [Path.extend]
    exact hγO _
  by_cases hconst : ∃ s ∈ Icc (0 : ℝ) 1, ∃ t ∈ Icc (0 : ℝ) 1, P s ≠ P t
  · -- the recovery input applies
    have hPe : ContinuousOn P (Icc 0 1) := hval.comp_continuousOn hPc.2
    have hKc : IsCompact (P '' Icc 0 1) := isCompact_Icc.image_of_continuousOn hPe
    obtain ⟨a, ha, hball⟩ := o1pers_ball_margin hKc hO (image_subset_iff.mpr hPO)
    have hfin : E.len P 0 1 < ∞ := by rw [hPlen]; exact hγL.trans_le le_top
    -- the slack below `L`
    obtain ⟨η, hη, hηL⟩ : ∃ η : ℝ, 0 < η ∧ pathLength γ + ENNReal.ofReal η < L := by
      obtain ⟨r, hr, hrL⟩ := ENNReal.lt_iff_exists_add_pos_lt.mp hγL
      refine ⟨(r : ℝ), by exact_mod_cast hr, ?_⟩
      rwa [ENNReal.ofReal_coe_nnreal]
    have hrec := hquant P hPc hfin hconst O hO hPO a η ha hη
      (fun t ht => hball (P t) ⟨t, ht, rfl⟩)
    filter_upwards [hrec] with n hn
    obtain ⟨Q, hQc, hQe, hQO, -, hQlen, hQ0, hQ1⟩ := hn
    have h0 : Q 0 = HigherDimLFPP.ratPt p := (hQ0 p hP0).trans hP0
    have h1 : Q 1 = HigherDimLFPP.ratPt q := (hQ1 q hP1).trans hP1
    obtain ⟨η', hη'O, hη'len⟩ := S17.exists_path_of_isCurve (E := En n) hQc h0 h1 hQO
    refine ⟨η', hη'O, ?_⟩
    rw [hη'len]
    refine hQlen.trans ?_
    rw [hPlen]
    exact hηL.le
  · -- a constant limiting path: the endpoints agree
    push Not at hconst
    have hpq : HigherDimLFPP.ratPt p = HigherDimLFPP.ratPt q :=
      hP0.symm.trans ((hconst 0 ⟨le_rfl, zero_le_one⟩ 1 ⟨zero_le_one, le_rfl⟩).trans hP1)
    refine Eventually.of_forall fun n => ?_
    refine ⟨(Path.refl ((En n).pt (HigherDimLFPP.ratPt p))).cast rfl (by rw [hpq]), fun t => ?_, ?_⟩
    · show HigherDimLFPP.ratPt p ∈ O
      exact hP0 ▸ hPO ⟨le_rfl, zero_le_one⟩
    · show pathLength (Path.refl ((En n).pt (HigherDimLFPP.ratPt p))) ≤ L
      rw [pathLength_refl]
      exact bot_le

/-- **Finitely many limiting routes persist on one common tail.** `pairs` is any finite family of rational
endpoint pairs, each with a limiting route in its own open set below its own budget. -/
theorem o1pers_routes_finite {En : ℕ → ExtMetric (Space d)} {E : ExtMetric (Space d)}
    (hval : Continuous E.val) (hquant : S15.QuantitativeRationalLinkRecoveryInput En E)
    {ι : Type*} [Finite ι] (p q : ι → Fin d → ℚ) (O : ι → Set (Space d)) (hO : ∀ i, IsOpen (O i))
    (L : ι → ℝ≥0∞)
    (hlim : ∀ i, ∃ γ : Path (E.pt (HigherDimLFPP.ratPt (p i))) (E.pt (HigherDimLFPP.ratPt (q i))),
      (∀ t, E.val (γ t) ∈ O i) ∧ pathLength γ < L i) :
    ∀ᶠ n in atTop, ∀ i, ∃ η : Path ((En n).pt (HigherDimLFPP.ratPt (p i)))
        ((En n).pt (HigherDimLFPP.ratPt (q i))),
      (∀ t, (En n).val (η t) ∈ O i) ∧ pathLength η ≤ L i := by
  refine Filter.eventually_all.mpr fun i => ?_
  obtain ⟨γ, hγO, hγL⟩ := hlim i
  exact o1pers_route_eventually hval hquant (p i) (q i) (hO i) γ hγO hγL

end PositiveQMetric

#print axioms PositiveQMetric.o1pers_epiInput
#print axioms PositiveQMetric.o1pers_metricEpi
#print axioms PositiveQMetric.o1pers_quantInput
#print axioms PositiveQMetric.o1pers_curve_of_path
#print axioms PositiveQMetric.o1pers_ball_margin
#print axioms PositiveQMetric.o1pers_route_eventually
#print axioms PositiveQMetric.o1pers_routes_finite
