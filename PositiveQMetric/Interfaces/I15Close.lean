import PositiveQMetric.Interfaces.I15StrongRigidity
import PositiveQMetric.Interfaces.I16EnhancedTransfer
import PositiveQMetric.S14.B_CrossingBorel
import PositiveQMetric.S14.B_Scaling
import PositiveQMetric.S19.Rescaling
import PositiveQMetric.S21.OptimalStrong

/-!
# I15 with the landed producers: fewer inputs

`i15_holds` (`I15StrongRigidity.lean`) takes interface I13 and `I15SectionInputs`. Two of
its section inputs are now proved, for every canonical normalized strong rule `Ecan`:

* **SV-14.20, the canonical crossing quantiles** (`I15CrossingQuantilesInput`), proved
  outright for a *strong* canonical rule at its exact power profile `r^{ξQ}`
  (`i15_crossingQuantiles_power`). The data are a fixed compact template: the two disjoint
  continua of SV-21.4 (`s21_two_disjoint_continua`) in a closed ball `U`.
  * Exact covariance and the constant Weyl rule (`S14.ae_crossing_rescaling_of_exact_covariance`)
    give `X_r = s_r(0)·X ∘ T_r` with `T_r h = h(r·) − h_r(0)`.
  * `T_r` preserves the pinned law (`s19_map_normalizedDilation`), and `X` is Borel
    (`S14.closedCrossingBorelInput_of_compact`). So the normalized crossing has the same
    law at every radius.
  * `X > 0` everywhere: the distance is lower semicontinuous and separating, and the two
    continua are disjoint and compact.
  * `X < ∞` a.s. by axiom (v), in the open ball inside `U`.
  * Hence the deterministic 3/4 quantiles (`i15_quantile_bounds`). No §11/§12 input is used.
    SV-14.20's printed route ("the two 3/4 crossing quantiles from 11.1/§12") is needed
    only for a canonical rule not yet known to be strong; here strength is a premise.
* **SV-11.16 / Proposition 12.7, intrinsic rational density** (`I15RationalDensityInput`):
  from IF-16's Lusin transfer `i16_ae_geometry_of_enhanced` (`I16EnhancedTransfer.lean`)
  and IF-09's `I09EnhancedLimitInput p`. That is already a field of Theorem 1.2's
  open-input record (`S01.Theorem12OpenInputs2.enhancedLimit`), so no new obligation is added.

Remaining per canonical rule: SV-14.18's density comparison at the power profile
(`I15StrongProfileDenseInput p Ecan (i15PowerProfile p)`). Remaining per pair: the four
§13.12 inputs of `I15PairInputs`, unchanged. `planning/reports/IF-15.md` says why each could
not yet be discharged.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace PositiveQMetric.Interfaces

open Assembly

/-- The exact power profile `r ↦ r^{ξQ}` of a strong rule. -/
def i15PowerProfile (p : Parameters) : ℝ → ℝ := fun r => r ^ (p.ξ.1 * Q p)

theorem i15PowerProfile_pos (p : Parameters) {r : ℝ} (hr : 0 < r) : 0 < i15PowerProfile p r :=
  Real.rpow_pos_of_pos hr _

/-- Cancelling a positive finite factor on the right. -/
theorem i15_mul_le_mul_iff {x y c : ℝ≥0∞} (h0 : c ≠ 0) (ht : c ≠ ⊤) :
    x * c ≤ y * c ↔ x ≤ y := by
  constructor
  · intro h
    have h' : x * c * c⁻¹ ≤ y * c * c⁻¹ := by gcongr
    rwa [mul_assoc, mul_assoc, ENNReal.mul_inv_cancel h0 ht, mul_one, mul_one] at h'
  · intro h
    gcongr

/-- An almost surely positive and finite measurable variable has deterministic
3/4 lower and upper quantile bounds. -/
theorem i15_quantile_bounds {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {X : Ω → ℝ≥0∞} (hX : Measurable X)
    (hpos : ∀ᵐ ω ∂μ, 0 < X ω) (hfin : ∀ᵐ ω ∂μ, X ω < ∞) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ (3 / 4 : ℝ≥0∞) ≤ μ {ω | ENNReal.ofReal a ≤ X ω} ∧
      (3 / 4 : ℝ≥0∞) ≤ μ {ω | X ω ≤ ENNReal.ofReal b} := by
  have h34 : (3 / 4 : ℝ≥0∞) < 1 := by
    rw [ENNReal.div_lt_iff (Or.inl (by norm_num)) (Or.inl (by norm_num))]
    norm_num
  -- lower bound
  set S : ℕ → Set Ω := fun n => {ω | ENNReal.ofReal (1 / ((n : ℝ) + 1)) ≤ X ω} with hS
  have hSmono : Monotone S := by
    intro m n hmn ω hω
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) hω
    apply one_div_le_one_div_of_le (by positivity)
    have : (m : ℝ) ≤ n := by exact_mod_cast hmn
    linarith
  have hSmeas : ∀ n, MeasurableSet (S n) := fun n => measurableSet_le measurable_const hX
  have hSunion : μ (⋃ n, S n) = 1 := by
    rw [← prob_compl_eq_zero_iff (MeasurableSet.iUnion hSmeas)]
    refine measure_mono_null (fun ω hω => ?_) (ae_iff.mp hpos)
    intro hpos'
    apply hω
    rcases eq_or_ne (X ω) ⊤ with htop | hne
    · exact mem_iUnion.2 ⟨0, by simp only [hS, mem_ofPred_eq, htop, le_top]⟩
    · have ht : 0 < (X ω).toReal := ENNReal.toReal_pos hpos'.ne' hne
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt ht
      refine mem_iUnion.2 ⟨n, ?_⟩
      change ENNReal.ofReal (1 / ((n : ℝ) + 1)) ≤ X ω
      rw [← ENNReal.ofReal_toReal hne]
      exact ENNReal.ofReal_le_ofReal hn.le
  have hSlim : Tendsto (fun n => μ (S n)) atTop (𝓝 1) := by
    have := tendsto_measure_iUnion_atTop (μ := μ) hSmono
    rwa [hSunion] at this
  obtain ⟨n, hn⟩ := (hSlim.eventually (lt_mem_nhds h34)).exists
  -- upper bound
  set T : ℕ → Set Ω := fun n => {ω | X ω ≤ ENNReal.ofReal ((n : ℝ) + 1)} with hT
  have hTmono : Monotone T := by
    intro m n hmn ω hω
    refine le_trans hω (ENNReal.ofReal_le_ofReal ?_)
    have : (m : ℝ) ≤ n := by exact_mod_cast hmn
    linarith
  have hTmeas : ∀ n, MeasurableSet (T n) := fun n => measurableSet_le hX measurable_const
  have hTunion : μ (⋃ n, T n) = 1 := by
    rw [← prob_compl_eq_zero_iff (MeasurableSet.iUnion hTmeas)]
    refine measure_mono_null (fun ω hω => ?_) (ae_iff.mp hfin)
    intro hfin'
    apply hω
    obtain ⟨m, hm⟩ := exists_nat_ge (X ω).toReal
    refine mem_iUnion.2 ⟨m, ?_⟩
    change X ω ≤ ENNReal.ofReal ((m : ℝ) + 1)
    rw [← ENNReal.ofReal_toReal hfin'.ne]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hTlim : Tendsto (fun n => μ (T n)) atTop (𝓝 1) := by
    have := tendsto_measure_iUnion_atTop (μ := μ) hTmono
    rwa [hTunion] at this
  obtain ⟨m, hm⟩ := (hTlim.eventually (lt_mem_nhds h34)).exists
  exact ⟨1 / ((n : ℝ) + 1), (m : ℝ) + 1, by positivity, by positivity, hn.le, hm.le⟩

/-- **SV-14.20 for a strong canonical rule** (`CanonicalCrossingQuantilesInput` at the exact
power profile), with a fixed compact template. No §11/§12 input: the law of the normalized
crossing is the same at every radius (exact covariance and the pinned-law invariance of
`T_r h = h(r·) − h_r(0)`). The radius-one crossing is positive (lower semicontinuity and
separation on two disjoint continua) and a.s. finite (axiom (v)). -/
theorem i15_crossingQuantiles_power (p : Parameters) (Ecan : Rule p) (hE : Strong p Ecan) :
    ∃ U K₁ K₂ : Set (Space p.d), IsCompact U ∧ IsCompact K₁ ∧ IsCompact K₂ ∧
      I15CrossingQuantilesInput p Ecan (i15PowerProfile p) U K₁ K₂ := by
  have hd1 : 1 ≤ p.d := le_trans (by norm_num) p.dimension
  have hd2 : 2 ≤ p.d := le_trans (by norm_num) p.dimension
  obtain ⟨hprob, hnorm, -⟩ := HigherDimLQGMetric.normLGFLaw_spec_holds p.d hd2
  have := hprob
  obtain ⟨K₁, K₂, hK₁, hK₂, hK₁c, hK₂c, hK₁n, hK₂n, hdisj⟩ := s21_two_disjoint_continua hd1
  obtain ⟨R, hR⟩ := (hK₁.union hK₂).isBounded.subset_ball (0 : Space p.d)
  have hRpos : 0 < R := by
    obtain ⟨x, hx⟩ := hK₁n.nonempty
    exact Metric.pos_of_mem_ball (hR (Or.inl hx))
  set V : Set (Space p.d) := Metric.ball 0 R with hVdef
  set U : Set (Space p.d) := Metric.closedBall 0 R with hUdef
  have hVU : V ⊆ U := Metric.ball_subset_closedBall
  have hU : IsCompact U := isCompact_closedBall 0 R
  set X : Distribution p.d → ℝ≥0∞ := fun h => internalSetDist (Ecan h) U K₁ K₂ with hXdef
  have hXmeas : Measurable X :=
    S14.closedCrossingBorelInput_of_compact p U K₁ K₂ hU hK₁ hK₂ Ecan hE.2.1.borel
  -- positivity, for every field
  have hXpos : ∀ h, 0 < X h := by
    intro h
    have hne : (K₁ ×ˢ K₂).Nonempty := hK₁n.nonempty.prod hK₂n.nonempty
    obtain ⟨z0, hz0, hmin⟩ := LowerSemicontinuousOn.exists_isMinOn hne (hK₁.prod hK₂)
      ((Ecan h).2.2.lowerSemicontinuousOn _)
    have hz0ne : z0.1 ≠ z0.2 := fun heq => Set.disjoint_left.mp hdisj hz0.1 (heq ▸ hz0.2)
    have hm : 0 < (Ecan h).1 z0 := by
      refine pos_iff_ne_zero.2 fun h0 => hz0ne ?_
      exact ((Ecan h).toExtMetric.eq_zero_iff z0.1 z0.2).mp h0
    refine lt_of_lt_of_le hm (le_iInf₂ fun x hx => le_iInf₂ fun y hy => ?_)
    calc (Ecan h).1 z0 ≤ (Ecan h).1 (x, y) := isMinOn_iff.mp hmin (x, y) ⟨hx, hy⟩
      _ ≤ internal (Ecan h) U x y := by
          unfold internal
          exact LQGMetric.MetricGeometry.edist_le_internalEDist
            ((Ecan h).toExtMetric.pt '' U) ((Ecan h).toExtMetric.pt x)
            ((Ecan h).toExtMetric.pt y)
  -- finiteness, almost surely (axiom (v) in the open ball)
  have hXfin : ∀ᵐ h ∂HigherDimLQGMetric.normLGFLaw p.d, X h < ∞ := by
    have hV : IsConnected V := (convex_ball (0 : Space p.d) R).isConnected
      (Metric.nonempty_ball.2 hRpos)
    have h1 := hE.2.1.set_finite (HigherDimLQGMetric.normLGFLaw p.d) id hnorm.1.isLGFPlusCont
      ⟨V, Metric.isOpen_ball⟩ hV K₁ K₂ hK₁ hK₂ hK₁c hK₂c hK₁n hK₂n
      (fun x hx => hR (Or.inl hx)) (fun x hx => hR (Or.inr hx)) hdisj
    filter_upwards [h1] with h hh
    refine lt_of_le_of_lt ?_ hh
    exact iInf₂_mono fun x _ => iInf₂_mono fun y _ =>
      LQGMetric.MetricGeometry.internalEDist_anti (image_mono hVU) _ _
  obtain ⟨a, b, ha, hb, hqa, hqb⟩ :=
    i15_quantile_bounds _ hXmeas (Eventually.of_forall hXpos) hXfin
  refine ⟨U, K₁, K₂, hU, hK₁, hK₂, a, b, ha, hb, fun r => ?_⟩
  set T : Distribution p.d → Distribution p.d := s19NormalizedDilation p r.1 with hTdef
  have hT : Measurable T := s19_measurable_normalizedDilation p r.1
  have hmap : (HigherDimLQGMetric.normLGFLaw p.d).map T = HigherDimLQGMetric.normLGFLaw p.d :=
    s19_map_normalizedDilation p r.2
  have hsc := S14.ae_crossing_rescaling_of_exact_covariance p Ecan hE.2.1 hE.2.2
    (HigherDimLQGMetric.normLGFLaw p.d) id hnorm r U K₁ K₂
  -- the unit at radius `r`
  have hunit : ∀ (c : ℝ) (h : Distribution p.d), 0 ≤ c →
      ENNReal.ofReal (c * i15PowerProfile p r.1 *
        Real.exp (p.ξ.1 * HigherDimLQGMetric.sphereAvg h r.1 0)) =
      ENNReal.ofReal c * ENNReal.ofReal (r.1 ^ (p.ξ.1 * Q p) *
        Real.exp (p.ξ.1 * HigherDimLQGMetric.sphereAvg h r.1 0)) := by
    intro c h hc
    rw [← ENNReal.ofReal_mul hc]
    congr 1
    simp only [i15PowerProfile]
    ring
  have hspos : ∀ h : Distribution p.d,
      ENNReal.ofReal (r.1 ^ (p.ξ.1 * Q p) *
        Real.exp (p.ξ.1 * HigherDimLQGMetric.sphereAvg h r.1 0)) ≠ 0 := fun h =>
    (ENNReal.ofReal_pos.2 (mul_pos (Real.rpow_pos_of_pos r.2 _) (Real.exp_pos _))).ne'
  constructor
  · calc (3 / 4 : ℝ≥0∞) ≤ HigherDimLQGMetric.normLGFLaw p.d {h | ENNReal.ofReal a ≤ X h} := hqa
      _ = (HigherDimLQGMetric.normLGFLaw p.d).map T {h | ENNReal.ofReal a ≤ X h} := by
          rw [hmap]
      _ = HigherDimLQGMetric.normLGFLaw p.d (T ⁻¹' {h | ENNReal.ofReal a ≤ X h}) :=
          Measure.map_apply hT (measurableSet_le measurable_const hXmeas)
      _ = _ := by
          refine measure_congr (hsc.mono fun h hh => ?_)
          simp only [id] at hh
          apply propext
          change ENNReal.ofReal a ≤ X (T h) ↔ ENNReal.ofReal (a * i15PowerProfile p r.1 *
            Real.exp (p.ξ.1 * HigherDimLQGMetric.sphereAvg h r.1 0)) ≤
              internalSetDist (Ecan h) ((fun x => r.1 • x) '' U) ((fun x => r.1 • x) '' K₁)
                ((fun x => r.1 • x) '' K₂)
          rw [hh, hunit a h ha.le, mul_comm (ENNReal.ofReal (r.1 ^ (p.ξ.1 * Q p) * _)),
            i15_mul_le_mul_iff (hspos h) ENNReal.ofReal_ne_top]
          rfl
  · calc (3 / 4 : ℝ≥0∞) ≤ HigherDimLQGMetric.normLGFLaw p.d {h | X h ≤ ENNReal.ofReal b} := hqb
      _ = (HigherDimLQGMetric.normLGFLaw p.d).map T {h | X h ≤ ENNReal.ofReal b} := by
          rw [hmap]
      _ = HigherDimLQGMetric.normLGFLaw p.d (T ⁻¹' {h | X h ≤ ENNReal.ofReal b}) :=
          Measure.map_apply hT (measurableSet_le hXmeas measurable_const)
      _ = _ := by
          refine measure_congr (hsc.mono fun h hh => ?_)
          simp only [id] at hh
          apply propext
          change X (T h) ≤ ENNReal.ofReal b ↔
            internalSetDist (Ecan h) ((fun x => r.1 • x) '' U) ((fun x => r.1 • x) '' K₁)
                ((fun x => r.1 • x) '' K₂) ≤ ENNReal.ofReal (b * i15PowerProfile p r.1 *
              Real.exp (p.ξ.1 * HigherDimLQGMetric.sphereAvg h r.1 0))
          rw [hh, hunit b h hb.le, mul_comm (ENNReal.ofReal (r.1 ^ (p.ξ.1 * Q p) * _)),
            i15_mul_le_mul_iff (hspos h) ENNReal.ofReal_ne_top]
          rfl

/-- **SV-11.16 for every canonical rule**, from IF-09's enhanced limit through IF-16's Lusin
transfer (`i16_ae_geometry_of_enhanced`). -/
theorem i15_rationalDensity_of_enhanced (p : Parameters) (hEnh : I09EnhancedLimitInput p)
    {Ecan : Rule p} (hCan : Canonical p Ecan) : I15RationalDensityInput p Ecan :=
  (i16_ae_geometry_of_enhanced p hEnh Ecan hCan).mono fun _ hh => hh.2.2

/-- The section inputs of I15 that are not yet proved: SV-14.18's density comparison at the
power profile, for every canonical normalized strong rule, and the four §13.12 inputs of
`I15PairInputs` against every strong competitor (unchanged; producers in `I15Inputs.lean`). -/
def I15CloseInputs (p : Parameters) : Prop :=
  ∀ Ecan : Rule p, Canonical p Ecan → Strong p Ecan → Normalized Ecan →
    I15StrongProfileDenseInput p Ecan (i15PowerProfile p) ∧
      ∀ Dcomp : Rule p, Strong p Dcomp → I15PairInputs p Ecan Dcomp

/-- `I15SectionInputs` from IF-09's enhanced limit and the remaining inputs. -/
theorem i15_sectionInputs_of_close (p : Parameters) (hEnh : I09EnhancedLimitInput p)
    (hrest : I15CloseInputs p) : I15SectionInputs p := by
  intro Ecan hCan hE hNE
  obtain ⟨hdense, hpairs⟩ := hrest Ecan hCan hE hNE
  obtain ⟨U, K₁, K₂, hU, hK₁, hK₂, hquant⟩ := i15_crossingQuantiles_power p Ecan hE
  exact ⟨⟨⟨i15PowerProfile p, U, K₁, K₂, fun r hr => i15PowerProfile_pos p hr, hU, hK₁, hK₂,
    hquant, hdense⟩, i15_rationalDensity_of_enhanced p hEnh hCan⟩, hpairs⟩

/-- **Assembly row I15 with fewer inputs.** Compared with `i15_holds`, the SV-14.20 crossing
quantiles (proved for strong rules) and the SV-11.16 rational density (from IF-09's enhanced
limit, a field of Theorem 1.2's open-input record) are no longer inputs. The interface
statement and `i15_holds` are unchanged. -/
theorem i15_holds_close (p : Parameters) (hI13 : ReferenceLawStatement p)
    (hEnh : I09EnhancedLimitInput p) (hrest : I15CloseInputs p) : StrongRigidityStatement p :=
  i15_holds p hI13 (i15_sectionInputs_of_close p hEnh hrest)

end PositiveQMetric.Interfaces

#print axioms PositiveQMetric.Interfaces.i15_quantile_bounds
#print axioms PositiveQMetric.Interfaces.i15_crossingQuantiles_power
#print axioms PositiveQMetric.Interfaces.i15_rationalDensity_of_enhanced
#print axioms PositiveQMetric.Interfaces.i15_sectionInputs_of_close
#print axioms PositiveQMetric.Interfaces.i15_holds_close
