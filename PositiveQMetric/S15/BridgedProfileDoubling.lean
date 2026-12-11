import PositiveQMetric.S15.BridgedCentreComparable
import PositiveQMetric.Interfaces.I11Close4

/-!
# PR-SV-15 round 4: IF-11's rescaling profiles are comparable

IF-11's common profile `c` is a *rescaling profile* of the canonical rule `E`
(`I11RescalingProfile`: `E_h(R·,R·) = c_R e^{ξ h_R(0)} E^{(R)}_{T_R h}` for canonical rules
`E^{(R)}`). The span envelope needs only `ProfileComparableInput c` (positivity and comparability
at boundedly related scales, `BridgedCentreComparable`), and this holds for every rescaling profile
as soon as canonical rules have a uniform upper tail at pairs of points of a bounded set
(`CanonicalPointUpperTailInput`, the limit form of Theorem 11.1(3)/(12.1)):

* the lower bound at scale `r` is the uniform middle-shell crossing quantile, already proved for
  rescaling profiles (`i11_middleCrossing_of_profile`, from Theorem 11.1(2));
* the upper bound at the same pair of points, rescaled by `r'`, is the canonical rule `E^{(r')}`
  at points of norm `≤ 2√d·lam`;
* `h_{r'}(0) - h_r(0)` is Gaussian with variance `≤ log lam + K` (Lemma 2.1), so its exponential
  moment is bounded (`lintegral_exp_abs_sphereAvg_sub_le`).

On the intersection of the three good events (probability `≥ 5/8`)
`a c_r e^{ξ h_r(0)} ≤ E(x₀, y₀) ≤ M c_{r'} e^{ξ h_{r'}(0)}`, so `c_r ≤ (M/a) e^{s₀} c_{r'}`.

* `CanonicalPointUpperTailInput`.
* **`profileComparable_of_rescaling`**.
* **`i11_cappedSpanEnvelope_pair_rescaling`**: IF-11's pair, both orders, with the bundle's own
  common profile (any rescaling profile of `E`), `d = 3`, with no (13.2) input.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace PositiveQMetric.S15

open Assembly

/-- **Uniform upper tail of canonical rules at pairs of points of a bounded set** (the limit form
of Theorem 11.1(3)/(12.1); owners §10/§13, SV-13.3): for every bound `L` and failure `q > 0` a
threshold `M` such that every canonical rule exceeds `M` at a pair of points of norm `≤ L` with
probability `≤ q`. -/
def CanonicalPointUpperTailInput (p : Parameters) : Prop :=
  ∀ L : ℝ, ∀ q : ℝ, 0 < q → ∃ M : ℝ, 0 < M ∧ ∀ E' : Rule p, Canonical p E' →
    ∀ u v : Space p.d, ‖u‖ ≤ L → ‖v‖ ≤ L →
      Interfaces.i11Law p {g | ENNReal.ofReal M < E' g (u, v)} ≤ ENNReal.ofReal q

/-- A vector of cubical radius one. -/
theorem exists_cubicalRadius_eq_one (p : Parameters) :
    ∃ e : Space p.d, cubicalRadius e = 1 := by
  have hd : 0 < p.d := by have := p.dimension; omega
  set v : Space p.d := EuclideanSpace.single (⟨0, hd⟩ : Fin p.d) (1 : ℝ) with hv
  have hv0 : cubicalRadius v ≠ 0 := by
    intro h0
    unfold cubicalRadius at h0
    have h1 := congrFun (norm_eq_zero.mp h0) ⟨0, hd⟩
    simp [hv] at h1
  have hv0' : 0 ≤ cubicalRadius v := norm_nonneg _
  refine ⟨(cubicalRadius v)⁻¹ • v, ?_⟩
  rw [Interfaces.i11_cubicalRadius_smul, abs_of_nonneg (inv_nonneg.mpr hv0'),
    inv_mul_cancel₀ hv0]

/-- **Rescaling profiles are comparable**, from XFER-1 and the canonical upper tail. -/
theorem profileComparable_of_rescaling {p : Parameters} (H : Interfaces.XferS11Inputs p)
    (hup : CanonicalPointUpperTailInput p) {E : Rule p} {c : ℝ → ℝ}
    (hc : Interfaces.I11RescalingProfile p E c) : ProfileComparableInput c := by
  have hd2 : 2 ≤ p.d := by have := p.dimension; omega
  have := s19_normLGFLaw_prob p
  have hh : HigherDimLQGMetric.IsWholeSpaceLGF (id : HigherDimLQGMetric.DistRd p.d → _)
      (Interfaces.i11Law p) := (HigherDimLQGMetric.normLGFLaw_spec_holds p.d hd2).2.1.1
  have hξ : 0 < p.ξ.1 := p.ξ.2
  refine ⟨fun r hr => (hc r hr).1, fun lam hlam => ?_⟩
  have hlam0 : 0 < lam := by linarith
  obtain ⟨e, he⟩ := exists_cubicalRadius_eq_one p
  have hsd : 0 ≤ Real.sqrt (p.d : ℝ) := Real.sqrt_nonneg _
  -- the three constants
  obtain ⟨aH, haH, hlow⟩ := Interfaces.i11_middleCrossing_of_profile H hc 1 one_pos
  obtain ⟨M, hM, hupM⟩ := hup (2 * lam * Real.sqrt p.d) (1 / 8) (by norm_num)
  obtain ⟨K, hK⟩ := HigherDimLQGMetric.exists_abs_variance_sphereAvg_sub_sub_log_le hd2 1
  set V : ℝ := Real.log lam + |K| with hV
  set w : ℝ := V * p.ξ.1 ^ 2 / 2 with hw
  set s₀ : ℝ := w + Real.log 16 with hs₀
  refine ⟨M / aH * Real.exp s₀, by positivity, fun r r' hr hr' h1 h2 => ?_⟩
  have hlogl : 0 ≤ Real.log lam := Real.log_nonneg hlam
  -- the field event
  set Z : Distribution p.d → ℝ≥0∞ := fun g => ENNReal.ofReal (Real.exp (p.ξ.1 *
    |HigherDimLQGMetric.sphereAvg g r 0 - HigherDimLQGMetric.sphereAvg g r' 0|)) with hZ
  have hZm : Measurable Z := by
    refine ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      (measurable_const.mul ?_))
    exact ((HigherDimLQGMetric.measurable_sphereAvg_left r 0).sub
      (HigherDimLQGMetric.measurable_sphereAvg_left r' 0)).abs
  have hmom : ∫⁻ g, Z g ∂(Interfaces.i11Law p) ≤ 2 * ENNReal.ofReal (Real.exp w) := by
    have h00 : ∀ R : ℝ, 0 < R → ‖(0 : Space p.d) - 0‖ ≤ 1 * R := fun R hR => by
      rw [sub_zero, norm_zero]; linarith
    rcases le_or_gt r r' with hle | hlt
    · have hb := hK hh hr hle 0 0 (h00 r' hr')
      have hlog : Real.log (r' / r) ≤ Real.log lam :=
        Real.log_le_log (div_pos hr' hr) ((div_le_iff₀ hr).mpr (by linarith))
      have hVar : Var[fun g => HigherDimLQGMetric.sphereAvg (id g) r 0 -
          HigherDimLQGMetric.sphereAvg (id g) r' 0; Interfaces.i11Law p] ≤ V := by
        have := (abs_le.mp hb).2
        have := le_abs_self K
        linarith
      exact lintegral_exp_abs_sphereAvg_sub_le hd2 hh hr hr' hξ.le 0 0 hVar
    · have hb := hK hh hr' hlt.le 0 0 (h00 r hr)
      have hlog : Real.log (r / r') ≤ Real.log lam :=
        Real.log_le_log (div_pos hr hr') ((div_le_iff₀ hr').mpr (by linarith))
      have hVar : Var[fun g => HigherDimLQGMetric.sphereAvg (id g) r' 0 -
          HigherDimLQGMetric.sphereAvg (id g) r 0; Interfaces.i11Law p] ≤ V := by
        have := (abs_le.mp hb).2
        have := le_abs_self K
        linarith
      have e1 : Z = fun g => ENNReal.ofReal (Real.exp (p.ξ.1 *
          |HigherDimLQGMetric.sphereAvg (id g) r' 0 - HigherDimLQGMetric.sphereAvg (id g) r 0|)) := by
        funext g; rw [hZ, abs_sub_comm]; rfl
      rw [e1]
      exact lintegral_exp_abs_sphereAvg_sub_le hd2 hh hr' hr hξ.le 0 0 hVar
  set bad3 : Set (Distribution p.d) := {g | ENNReal.ofReal (Real.exp s₀) ≤ Z g} with hbad3
  have hP3 : Interfaces.i11Law p bad3 ≤ ENNReal.ofReal (1 / 8) := by
    have hne : ENNReal.ofReal (Real.exp s₀) ≠ 0 := by
      rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]; exact Real.exp_pos _
    refine (meas_ge_le_lintegral_div hZm.aemeasurable hne ENNReal.ofReal_ne_top).trans ?_
    refine ENNReal.div_le_of_le_mul (hmom.trans (le_of_eq ?_))
    rw [← ENNReal.ofReal_mul (by norm_num), hs₀, Real.exp_add, Real.exp_log (by norm_num),
      ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
    congr 1
    ring
  -- the lower crossing event at scale `r`
  set bad1 : Set (Distribution p.d) := {g | ¬ MiddleShellLowerCrossing (Interfaces.i11Metric E g)
    0 r (aH * Interfaces.i11RawUnit p c r 0 g)} with hbad1
  have hP1 : Interfaces.i11Law p bad1 ≤ ENNReal.ofReal (1 / 8) := hlow r hr
  -- the rescaling identity at scale `r'` and the upper event
  obtain ⟨hcr', E', hE'c, -, hid⟩ := hc r' hr'
  set u : Space p.d := (r / r') • e with hu
  set v : Space p.d := (2 * (r / r')) • e with hv
  have hnorm : ∀ t : ℝ, 0 ≤ t → t ≤ 2 * lam → ‖t • e‖ ≤ 2 * lam * Real.sqrt p.d := by
    intro t ht0 htl
    have := norm_le_sqrt_mul_cubicalRadius (t • e)
    rw [Interfaces.i11_cubicalRadius_smul, he, abs_of_nonneg ht0, mul_one] at this
    nlinarith
  have hrr : r / r' ≤ lam := (div_le_iff₀ hr').mpr (by linarith)
  have hrr0 : 0 ≤ r / r' := (div_pos hr hr').le
  set bad2 : Set (Distribution p.d) := s19NormalizedDilation p r' ⁻¹'
    {g | ENNReal.ofReal M < E' g (u, v)} with hbad2
  have hP2 : Interfaces.i11Law p bad2 ≤ ENNReal.ofReal (1 / 8) := by
    calc Interfaces.i11Law p bad2
        ≤ (Interfaces.i11Law p).map (s19NormalizedDilation p r')
            {g | ENNReal.ofReal M < E' g (u, v)} :=
          Measure.le_map_apply (s19_measurable_normalizedDilation p r').aemeasurable _
      _ = Interfaces.i11Law p {g | ENNReal.ofReal M < E' g (u, v)} := by
          rw [s19_map_normalizedDilation p hr']
      _ ≤ ENNReal.ofReal (1 / 8) :=
          hupM E' hE'c u v (hnorm _ hrr0 (by linarith)) (hnorm _ (by positivity) (by linarith))
  set bad4 : Set (Distribution p.d) := {g | ¬ ∀ x y : Space p.d,
    E g (r' • x, r' • y) = ENNReal.ofReal (c r') *
      (ENNReal.ofReal (Real.exp (p.ξ.1 * HigherDimLQGMetric.sphereAvg g r' 0)) *
        E' (s19NormalizedDilation p r' g) (x, y))} with hbad4
  have hP4 : Interfaces.i11Law p bad4 = 0 := ae_iff.mp hid
  -- a common good point
  have htot : Interfaces.i11Law p (bad1 ∪ bad2 ∪ bad3 ∪ bad4) < 1 := by
    refine lt_of_le_of_lt (measure_union_le _ _) ?_
    rw [hP4, add_zero]
    refine lt_of_le_of_lt (measure_union_le _ _) ?_
    refine lt_of_le_of_lt (add_le_add (measure_union_le _ _) hP3) ?_
    refine lt_of_le_of_lt (add_le_add (add_le_add hP1 hP2) le_rfl) ?_
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
      ← ENNReal.ofReal_add (by norm_num) (by norm_num), ← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff one_pos).mpr (by norm_num)
  obtain ⟨g, hg⟩ : (bad1 ∪ bad2 ∪ bad3 ∪ bad4)ᶜ.Nonempty := by
    rw [nonempty_compl]
    intro heq
    rw [heq, measure_univ] at htot
    exact lt_irrefl _ htot
  simp only [mem_compl_iff, mem_union, not_or] at hg
  obtain ⟨⟨⟨hg1, hg2⟩, hg3⟩, hg4⟩ := hg
  simp only [hbad1, mem_ofPred_eq, not_not] at hg1
  simp only [hbad2, mem_preimage, mem_ofPred_eq, not_lt] at hg2
  simp only [hbad3, mem_ofPred_eq, not_le] at hg3
  simp only [hbad4, mem_ofPred_eq, not_not] at hg4
  -- the two bounds at the pair `x₀ = r e`, `y₀ = 2 r e`
  have hx0 : cubicalRadius (r • e - 0) = r := by
    rw [sub_zero, Interfaces.i11_cubicalRadius_smul, he, abs_of_pos hr, mul_one]
  have hy0 : cubicalRadius ((2 * r) • e - 0) = 2 * r := by
    rw [sub_zero, Interfaces.i11_cubicalRadius_smul, he, abs_of_pos (by linarith), mul_one]
  have hlo := hg1 (r • e) ((2 * r) • e) hx0 hy0
  have hru : r' • u = r • e := by
    rw [hu, smul_smul, mul_div_cancel₀ _ hr'.ne']
  have hrv : r' • v = (2 * r) • e := by
    rw [hv, smul_smul]; congr 1; field_simp
  have hEq := hg4 u v
  rw [hru, hrv] at hEq
  have hA : 0 < Real.exp (p.ξ.1 * HigherDimLQGMetric.sphereAvg g r 0) := Real.exp_pos _
  have hB : 0 < Real.exp (p.ξ.1 * HigherDimLQGMetric.sphereAvg g r' 0) := Real.exp_pos _
  have hcr := (hc r hr).1
  have hreal : aH * (c r * Real.exp (p.ξ.1 * HigherDimLQGMetric.sphereAvg g r 0)) ≤
      c r' * Real.exp (p.ξ.1 * HigherDimLQGMetric.sphereAvg g r' 0) * M := by
    have hchain : ENNReal.ofReal (aH * (c r * Real.exp (p.ξ.1 *
        HigherDimLQGMetric.sphereAvg g r 0))) ≤
        ENNReal.ofReal (c r' * Real.exp (p.ξ.1 * HigherDimLQGMetric.sphereAvg g r' 0) * M) := by
      calc ENNReal.ofReal (aH * (c r * Real.exp (p.ξ.1 * HigherDimLQGMetric.sphereAvg g r 0)))
          ≤ (Interfaces.i11Metric E g) (r • e, (2 * r) • e) := hlo
        _ = E g (r • e, (2 * r) • e) := rfl
        _ = ENNReal.ofReal (c r') *
              (ENNReal.ofReal (Real.exp (p.ξ.1 * HigherDimLQGMetric.sphereAvg g r' 0)) *
                E' (s19NormalizedDilation p r' g) (u, v)) := hEq
        _ ≤ ENNReal.ofReal (c r') *
              (ENNReal.ofReal (Real.exp (p.ξ.1 * HigherDimLQGMetric.sphereAvg g r' 0)) *
                ENNReal.ofReal M) := by gcongr
        _ = ENNReal.ofReal (c r' * Real.exp (p.ξ.1 * HigherDimLQGMetric.sphereAvg g r' 0) * M) := by
            rw [ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ c r' * Real.exp (p.ξ.1 *
              HigherDimLQGMetric.sphereAvg g r' 0)), ENNReal.ofReal_mul hcr'.le, mul_assoc]
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hchain
  -- the field term
  have hfield : Real.exp (p.ξ.1 * HigherDimLQGMetric.sphereAvg g r' 0) ≤
      Real.exp s₀ * Real.exp (p.ξ.1 * HigherDimLQGMetric.sphereAvg g r 0) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have h3 := (ENNReal.ofReal_lt_ofReal_iff (Real.exp_pos _)).mp hg3
    have h3' := Real.exp_lt_exp.mp h3
    have habs := neg_abs_le (HigherDimLQGMetric.sphereAvg g r 0 -
      HigherDimLQGMetric.sphereAvg g r' 0)
    nlinarith
  -- conclusion
  have hkey : c r * (aH * Real.exp (p.ξ.1 * HigherDimLQGMetric.sphereAvg g r 0)) ≤
      (M / aH * Real.exp s₀ * c r') * (aH * Real.exp (p.ξ.1 * HigherDimLQGMetric.sphereAvg g r 0)) := by
    have e1 : (M / aH * Real.exp s₀ * c r') *
        (aH * Real.exp (p.ξ.1 * HigherDimLQGMetric.sphereAvg g r 0)) =
        c r' * M * (Real.exp s₀ * Real.exp (p.ξ.1 * HigherDimLQGMetric.sphereAvg g r 0)) := by
      field_simp
    rw [e1]
    calc c r * (aH * Real.exp (p.ξ.1 * HigherDimLQGMetric.sphereAvg g r 0))
        = aH * (c r * Real.exp (p.ξ.1 * HigherDimLQGMetric.sphereAvg g r 0)) := by ring
      _ ≤ c r' * Real.exp (p.ξ.1 * HigherDimLQGMetric.sphereAvg g r' 0) * M := hreal
      _ = c r' * M * Real.exp (p.ξ.1 * HigherDimLQGMetric.sphereAvg g r' 0) := by ring
      _ ≤ c r' * M * (Real.exp s₀ * Real.exp (p.ξ.1 * HigherDimLQGMetric.sphereAvg g r 0)) :=
          mul_le_mul_of_nonneg_left hfield (by positivity)
  exact le_of_mul_le_mul_right hkey (by positivity)

/-- **IF-11's pair, both orders, with the bundle's own common profile** (`d = 3`): for any
rescaling profile `c` of `E` with `c ≥ 0` (the bundle's clauses), the capped span envelopes of `D`
and `E` in the unit `c_r e^{ξ h_r}` from XFER-1, S21's sublevel locality and the annulus-box core
moments of each rule, and the canonical upper tail. No (13.2) input. -/
theorem i11_cappedSpanEnvelope_pair_rescaling {p : Parameters} (hd3 : p.d ≤ 3)
    (H : Interfaces.XferS11Inputs p) (hup : CanonicalPointUpperTailInput p) {D E : Rule p}
    (hD : Canonical p D) (hDpre : PreStrong p D) (hE : Canonical p E) (hEpre : PreStrong p E)
    {c : ℝ → ℝ} (hprof : Interfaces.I11RescalingProfile p E c)
    (hsubD : S21LocalSublevelInput p D) (hsubE : S21LocalSublevelInput p E)
    {κD κE : ℝ} (hκD : 0 < κD) (hκE : 0 < κE)
    (hmD : AnnulusCoreMomentsInput p.ξ.1 c κD (Interfaces.i11Law p) id (Interfaces.i11Metric D))
    (hmE : AnnulusCoreMomentsInput p.ξ.1 c κE (Interfaces.i11Law p) id (Interfaces.i11Metric E)) :
    ∃ AH₀ : ℝ, ∀ AUp ARev : ℝ, AH₀ ≤ AUp → AH₀ ≤ ARev →
      S18CappedSpanEnvelopeInput (Interfaces.i11Law p) (Interfaces.i11Metric D)
          (Interfaces.i11RawUnit p c) AUp ∧
        S18CappedSpanEnvelopeInput (Interfaces.i11Law p) (Interfaces.i11Metric E)
          (Interfaces.i11RawUnit p c) ARev :=
  i11_cappedSpanEnvelope_pair_cmp hd3 H hD hDpre hE hEpre
    (profileComparable_of_rescaling H hup hprof) hsubD hsubE hκD hκE hmD hmE

end PositiveQMetric.S15

#print axioms PositiveQMetric.S15.exists_cubicalRadius_eq_one
#print axioms PositiveQMetric.S15.profileComparable_of_rescaling
#print axioms PositiveQMetric.S15.i11_cappedSpanEnvelope_pair_rescaling
