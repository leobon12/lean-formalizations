import PositiveQMetric.S07.PointMoments
import PositiveQMetric.S07.GlobalSupPowers
import PositiveQMetric.S07.PolygonFallback

/-!
# Integration of the actual selected core and endpoint chains

SV-07.7, Lemma 7.2 / (7.4), paper text lines 1548–1563, with the
first-depth bookkeeping from Lemma 4.5, lines 1164–1171. The local
assembly below consumes the literal scalar costs produced by raw routing;
it never assumes a normalized point-distance moment.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal

namespace PositiveQMetric

/-- Supremum on the actual nonempty compact working cube is a measurable
functional of a continuous field. -/
theorem measurable_s07_globalSup {d : ℕ} {R : ℝ} (hR : 0 ≤ R) :
    Measurable (fun f : C(Space d, ℝ) => s07_globalSup f R) := by
  letI : CompactSpace (HigherDimLFPP.Osc.box (0 : Space d) R) :=
    isCompact_iff_compactSpace.mp (HigherDimLFPP.Osc.isCompact_box _ _)
  letI : Nonempty (HigherDimLFPP.Osc.box (0 : Space d) R) :=
    ⟨⟨0, fun i => by simpa only [PiLp.zero_apply, sub_zero, abs_zero] using hR⟩⟩
  exact LQGMetric.DDDF.measurable_iSup_of_continuous
    (fun f => f.continuous.comp continuous_subtype_val)
    (fun z => (continuous_eval_const z.1).measurable)

/-- Every deterministic branch of the actual selected core budget is
measurable; the selected-depth event is allowed to depend on the fields. -/
theorem measurable_s07_selectedCoreBudget {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (H X : ℕ → Ω → C(Space d, ℝ)) (hH : ∀ r, Measurable (H r))
    (hX : ∀ r, Measurable (X r)) (ξ C L Lf : ℝ)
    {R Rf : ℝ} (hR : 0 ≤ R) (hRf : 0 ≤ Rf) (n r : ℕ) :
    Measurable (s07_selectedCoreBudget H X ξ C L Lf R Rf n r) := by
  by_cases hr : r ≤ n
  · by_cases hr' : r<n
    · have he : s07_selectedCoreBudget H X ξ C L Lf R Rf n r = fun ω =>
          L*Real.exp (C*(r:ℝ))*Real.exp (ξ*s07_globalSup (H r ω) R) := by
        funext ω; simp only [s07_selectedCoreBudget, if_pos hr, if_pos hr']
      rw [he]
      exact (((measurable_s07_globalSup hR).comp (hH r)).const_mul ξ).exp.const_mul _
    · have he : s07_selectedCoreBudget H X ξ C L Lf R Rf n r = fun ω =>
          L*Real.exp (C*(r:ℝ))*Real.exp (ξ*s07_globalSup (X r ω) R) := by
        funext ω; simp only [s07_selectedCoreBudget, if_pos hr, if_neg hr']
      rw [he]
      exact (((measurable_s07_globalSup hR).comp (hX r)).const_mul ξ).exp.const_mul _
  · have he : s07_selectedCoreBudget H X ξ C L Lf R Rf n r = fun ω =>
        Lf*Real.exp (Real.log 2*(n:ℝ))*Real.exp (ξ*s07_globalSup (X n ω) Rf) := by
      funext ω; simp only [s07_selectedCoreBudget, if_neg hr]
    rw [he]
    exact (((measurable_s07_globalSup hRf).comp (hX n)).const_mul ξ).exp.const_mul _

/-- Coarse-core and terminal-fallback powers have one exponential bound
in the selected depth, uniformly over the cutoff. The fallback uses its
actual cutoff `n`, and `n<r` absorbs it into the same bound. -/
theorem selected_core_budget_power_moments
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {H X : ℕ → Ω → C(Space d, ℝ)}
    (hSup : S02GlobalSupMomentInput P H X)
    {ξ C L Lf R Rf q : ℝ} (hξ : 0 < ξ) (hC : 0 ≤ C)
    (hL : 0 ≤ L) (hLf : 0 ≤ Lf) (hR : 0 < R) (hRf : 0 < Rf) (hq : 0 < q) :
    ∃ A : ℝ, 0 < A ∧ ∀ n r : ℕ,
      Integrable (fun ω => (s07_selectedCoreBudget H X ξ C L Lf R Rf n r ω)^q) P ∧
      (∫ ω,(s07_selectedCoreBudget H X ξ C L Lf R Rf n r ω)^q ∂P) ≤
        Real.exp (A*((r:ℝ)+1)) := by
  obtain ⟨A1,hA1,hMom1⟩ := global_sup_power_moments hSup hL hC hξ hq hR
  obtain ⟨A2,hA2,hMom2⟩ := global_sup_power_moments hSup hLf
    (Real.log_pos (by norm_num : (1:ℝ)<2)).le hξ hq hRf
  refine ⟨max A1 A2, lt_of_lt_of_le hA1 (le_max_left _ _), ?_⟩
  intro n r
  by_cases hr : r≤n
  · have hBound : Real.exp (A1*((r:ℝ)+1)) ≤ Real.exp (max A1 A2*((r:ℝ)+1)) := by
      apply Real.exp_le_exp.mpr
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    by_cases hr' : r<n
    · simpa only [s07_selectedCoreBudget, if_pos hr, if_pos hr'] using
        ⟨(hMom1 r).1.1, (hMom1 r).1.2.trans hBound⟩
    · simpa only [s07_selectedCoreBudget, if_pos hr, if_neg hr'] using
        ⟨(hMom1 r).2.1, (hMom1 r).2.2.trans hBound⟩
  · have hn : (n:ℝ) ≤ r := by exact_mod_cast (show n≤r by omega)
    have hBound : Real.exp (A2*((n:ℝ)+1)) ≤ Real.exp (max A1 A2*((r:ℝ)+1)) := by
      apply Real.exp_le_exp.mpr
      exact mul_le_mul (le_max_right _ _) (by linarith)
        (by positivity) (le_trans hA1.le (le_max_left _ _))
    simpa only [s07_selectedCoreBudget, if_neg hr] using
      ⟨(hMom2 n).2.1, (hMom2 n).2.2.trans hBound⟩

/-- The full selected core, including the actual terminal and polygon
fallback branches, has a uniform small moment without independence of
its selected depth and the field. -/
theorem selected_core_budget_uniform_moment
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (H X : ℕ → Ω → C(Space d, ℝ)) (hHm : ∀ r, Measurable (H r))
    (hXm : ∀ r, Measurable (X r))
    (hSup : S02GlobalSupMomentInput P H X)
    {ξ C L Lf R Rf u Ctail ctail : ℝ} (hξ : 0 < ξ) (hC : 0 ≤ C)
    (hL : 0 ≤ L) (hLf : 0 ≤ Lf) (hR : 0 < R) (hRf : 0 < Rf)
    (hu : 0 < u) (hCtail : 0 < Ctail) (hctail : 0 < ctail) (j0 : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ (n : ℕ) (T : Ω → ℕ), Measurable T →
      (∀ ω,T ω≤n+1) →
      (∀ r,j0≤r → P.real {ω | r<T ω} ≤
        Ctail*Real.exp (-ctail*(r:ℝ)^2/Real.log (r+2))) →
      Integrable (fun ω => (s07_selectedCoreBudget H X ξ C L Lf R Rf n (T ω) ω)^u) P ∧
      (∫ ω,(s07_selectedCoreBudget H X ξ C L Lf R Rf n (T ω) ω)^u ∂P) ≤ B := by
  obtain ⟨A,hA,hMom⟩ := selected_core_budget_power_moments hSup hξ hC hL hLf hR hRf
    (show 0<2*u by positivity)
  obtain ⟨B,hB,hBudget⟩ := selected_depth_uniform_moment (A:=A) hCtail hctail hu j0
  refine ⟨B,hB,?_⟩
  intro n T hT hTN htail
  apply hBudget P (n+1) T (s07_selectedCoreBudget H X ξ C L Lf R Rf n) hT hTN
  · intro r
    exact measurable_s07_selectedCoreBudget H X hHm hXm ξ C L Lf hR.le hRf.le n r
  · intro r ω
    dsimp [s07_selectedCoreBudget]
    split_ifs <;> positivity
  · intro r
    exact (hMom n r).1
  · intro r
    exact (hMom n r).2
  · exact htail

/-- Internal integration step for the literal normalized routing bound.
The premise is a pathwise cost inequality, supplied by normalization of
the raw earlier-section construction. Integrability of the distance is
proved here, before using ordinary expectations. -/
theorem normalized_point_moment_of_cost_bound
    {d : ℕ} {ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (Γ : E22BufferedFamily d ι)
    (H X : ℕ → Ω → C(Space d, ℝ)) (hHm : ∀ r, Measurable (H r))
    (hXm : ∀ r, Measurable (X r))
    (hLocal : E21LocalSupMomentInput P (fun k x ω => H k ω x)
      (fun k x ω => X k ω x))
    (hSup : S02GlobalSupMomentInput P H X)
    {ξ Q δ p u C L Lf R A a Ctail ctail : ℝ}
    (hξ : 0 < ξ) (hδ : δ < ξ*Q-2*p*ξ^2)
    (hu : 0 < u) (hu1 : u ≤ 1) (hu4p : u ≤ 4*p)
    (hC : 0 ≤ C) (hL : 1 ≤ L) (hLf : 0 ≤ Lf)
    (hR : 0 < R) (hA : 0 < A) (ha : 0 ≤ a)
    (hCtail : 0 < Ctail) (hctail : 0 < ctail) (j0 : ℕ)
    (B : ℕ → ℝ) (hB : ∀ n,0 < B n)
    (T : ℕ → ι → Ω → ℕ) (hT : ∀ n g,Measurable (T n g))
    (hTN : ∀ n g ω,T n g ω ≤ n+1)
    (htail : ∀ n g r,j0≤r → P.real {ω | r<T n g ω} ≤
      Ctail*Real.exp (-ctail*(r:ℝ)^2/Real.log (r+2)))
    (hcost : ∀ n g ω,
      HigherDimLFPP.lfppDistOn ξ (X n ω) (Γ.domain g) (Γ.x g) (Γ.y g)/B n ≤
        s07_selectedCoreBudget H X ξ C L Lf R Γ.R n (T n g ω) ω +
        s07_endpointBudget H X ξ (ξ*Q-δ) L A a n (Γ.x g) ω +
        s07_endpointBudget H X ξ (ξ*Q-δ) L A a n (Γ.y g) ω) :
    ∃ M : ℝ,0 < M ∧ ∀ n g,
      Integrable (fun ω =>
        (HigherDimLFPP.lfppDistOn ξ (X n ω) (Γ.domain g) (Γ.x g) (Γ.y g)/B n)^u) P ∧
      (∫ ω,(HigherDimLFPP.lfppDistOn ξ (X n ω)
        (Γ.domain g) (Γ.x g) (Γ.y g)/B n)^u ∂P) ≤ M := by
  obtain ⟨Mc,hMc,hCore⟩ := selected_core_budget_uniform_moment H X hHm hXm hSup
    hξ hC (by linarith : 0≤L) hLf hR Γ.R_pos hu hCtail hctail j0
  obtain ⟨Me,hMe,hEnd⟩ := normalized_endpoint_budget_moment H X hLocal hξ hδ hu hu1
    hu4p hL hA ha (Metric.isBounded_closedBall (x := (0 : Space d)) (r := Γ.R))
  refine ⟨Mc+2*Me,by positivity,?_⟩
  intro n g
  have hjoin := (buffered_family_distance_le_sup Γ hξ.le (0 : C(Space d,ℝ)) g).1
  have hx : Γ.x g ∈ Metric.closedBall (0 : Space d) Γ.R := by
    rw [Metric.mem_closedBall,dist_zero_right]
    exact Γ.bounded g _ hjoin.mem_left
  have hy : Γ.y g ∈ Metric.closedBall (0 : Space d) Γ.R := by
    rw [Metric.mem_closedBall,dist_zero_right]
    exact Γ.bounded g _ hjoin.mem_right
  let Z : Ω → ℝ := fun ω => s07_selectedCoreBudget H X ξ C L Lf R Γ.R n (T n g ω) ω
  let E : Space d → Ω → ℝ := fun x ω => s07_endpointBudget H X ξ (ξ*Q-δ) L A a n x ω
  let D : Ω → ℝ := fun ω =>
    HigherDimLFPP.lfppDistOn ξ (X n ω) (Γ.domain g) (Γ.x g) (Γ.y g)/B n
  have hZ0 : ∀ ω,0≤Z ω := by
    intro ω
    dsimp [Z,s07_selectedCoreBudget]
    split_ifs <;> positivity
  have hE0 : ∀ x ω,0≤E x ω := by
    intro x ω
    dsimp [E,s07_endpointBudget]
    exact add_nonneg (Finset.sum_nonneg fun k _ => by positivity) (by positivity)
  have hD0 : ∀ ω,0≤D ω := fun ω =>
    div_nonneg (HigherDimLFPP.lfppDistOn_nonneg _ _ _ _ _) (hB n).le
  have hDm : Measurable D :=
    ((HigherDimLFPP.measurable_lfppDistOn_continuousMap (Γ.isOpen g) ξ
      (Γ.x g) (Γ.y g)).comp (hXm n)).div_const (B n)
  have hpow : ∀ ω,(D ω)^u ≤ (Z ω)^u+(E (Γ.x g) ω)^u+(E (Γ.y g) ω)^u := by
    intro ω
    calc
      _ ≤ (Z ω+E (Γ.x g) ω+E (Γ.y g) ω)^u :=
        Real.rpow_le_rpow (hD0 ω) (hcost n g ω) hu.le
      _ ≤ (Z ω+E (Γ.x g) ω)^u+(E (Γ.y g) ω)^u :=
        Real.rpow_add_le_add_rpow (add_nonneg (hZ0 ω) (hE0 _ ω)) (hE0 _ ω) hu.le hu1
      _ ≤ _ := by
        linarith [Real.rpow_add_le_add_rpow (hZ0 ω) (hE0 (Γ.x g) ω) hu.le hu1]
  obtain ⟨hZi,hZbound⟩ := hCore n (T n g) (hT n g) (hTN n g) (htail n g)
  obtain ⟨hExi,hExbound⟩ := hEnd n (Γ.x g) hx
  obtain ⟨hEyi,hEybound⟩ := hEnd n (Γ.y g) hy
  have hMajor : Integrable (fun ω => (Z ω)^u+(E (Γ.x g) ω)^u+(E (Γ.y g) ω)^u) P :=
    (hZi.add hExi).add hEyi
  have hDi : Integrable (fun ω => (D ω)^u) P := hMajor.mono'
    (hDm.pow_const u).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (hD0 ω) _)]
      exact hpow ω)
  refine ⟨hDi,?_⟩
  calc
    _ ≤ ∫ ω,(Z ω)^u+(E (Γ.x g) ω)^u+(E (Γ.y g) ω)^u ∂P :=
      integral_mono_ae hDi hMajor (Filter.Eventually.of_forall hpow)
    _ = (∫ ω,(Z ω)^u ∂P)+(∫ ω,(E (Γ.x g) ω)^u ∂P)+
      (∫ ω,(E (Γ.y g) ω)^u ∂P) := by
        rw [integral_add _ hEyi, integral_add hZi hExi]
        exact hZi.add hExi
    _ ≤ _ := by linarith

end PositiveQMetric

#print axioms PositiveQMetric.selected_core_budget_power_moments
#print axioms PositiveQMetric.selected_core_budget_uniform_moment
#print axioms PositiveQMetric.normalized_point_moment_of_cost_bound
