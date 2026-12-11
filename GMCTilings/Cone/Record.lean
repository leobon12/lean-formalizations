import GMCTilings.Prototype.Statement

/-!
# The record calculus of a sublinear path (T2, Definition 2.I and Lemma 2.J)

For `S : C(ℝ, ℝ)` that is sublinear in both directions and `κ > 0`, with `X_t = S_t - κ t`: the running infimum is attained, the level
`J_t = -inf_{s ≤ t} X_s` is continuous, nondecreasing and onto `ℝ`, and the first passage `σ_y` satisfies `X_{σ_y} = -y`, `X_s > -y` for
`s < σ_y` and `σ_y ≤ t ↔ y ≤ J_t`. The record measure `ν = dJ` is the image of Lebesgue measure under `y ↦ σ_y`. Everything here is
deterministic.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace GMCTilings
namespace Cone

/-- Sublinearity in both directions, in the affine form that is visibly invariant under shifts. It is equivalent to `S_t/|t| → 0`
(`isSublinear_iff_tendsto`). -/
def IsSublinear (S : C(ℝ, ℝ)) : Prop := ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ t : ℝ, |S t| ≤ ε * |t| + C

theorem isSublinear_iff_tendsto (S : C(ℝ, ℝ)) :
    IsSublinear S ↔ Tendsto (fun t : ℝ => S t / |t|) (cocompact ℝ) (𝓝 0) := by
  constructor
  · intro hS
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨C, hC⟩ := hS (ε / 2) (by positivity)
    filter_upwards [tendsto_norm_cocompact_atTop.eventually_gt_atTop (max 1 (2 * |C| / ε))] with t ht
    have ht1 : 1 < |t| := lt_of_le_of_lt (le_max_left _ _) ht
    have ht2 : 2 * |C| / ε < |t| := lt_of_le_of_lt (le_max_right _ _) ht
    have htpos : 0 < |t| := by linarith
    rw [Real.dist_eq, sub_zero, abs_div, abs_abs, div_lt_iff₀ htpos]
    have h2 : 2 * |C| < |t| * ε := (div_lt_iff₀ hε).1 ht2
    have := hC t
    have hC' := le_abs_self C
    nlinarith
  · intro hS ε hε
    have h1 : ∀ᶠ t in cocompact ℝ, dist (S t / |t|) 0 < ε := (Metric.tendsto_nhds.1 hS) ε hε
    obtain ⟨K, hK, hKsub⟩ := (hasBasis_cocompact.eventually_iff).1 h1
    obtain ⟨L, hL⟩ := hK.isBounded.subset_closedBall (0 : ℝ)
    have hL' : K ⊆ Metric.closedBall (0 : ℝ) (max L 0) :=
      hL.trans (Metric.closedBall_subset_closedBall (le_max_left _ _))
    obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℝ) (max L 0)).exists_bound_of_continuousOn S.continuous.continuousOn
    have hC0 : |S 0| ≤ C := by
      simpa using hC 0 (Metric.mem_closedBall_self (le_max_right _ _))
    refine ⟨max C 0, fun t => ?_⟩
    have h3 : 0 ≤ ε * |t| := by positivity
    by_cases ht : t ∈ K
    · have := hC t (hL' ht)
      rw [Real.norm_eq_abs] at this
      linarith [le_max_left C 0]
    · have h4 := hKsub (show t ∈ Kᶜ from ht)
      rw [Real.dist_eq, sub_zero, abs_div, abs_abs] at h4
      by_cases ht0 : t = 0
      · rw [ht0]
        simp only [abs_zero, mul_zero, zero_add]
        exact hC0.trans (le_max_left _ _)
      · have htpos : 0 < |t| := abs_pos.2 ht0
        rw [div_lt_iff₀ htpos] at h4
        linarith [le_max_right C 0]

/-- The drifted path `X_t = S_t - κ t`. -/
def drift (κ : ℝ) (S : C(ℝ, ℝ)) (t : ℝ) : ℝ := S t - κ * t

theorem continuous_drift (κ : ℝ) (S : C(ℝ, ℝ)) : Continuous (drift κ S) := by
  unfold drift; fun_prop

variable {κ : ℝ} {S : C(ℝ, ℝ)}

theorem tendsto_drift_atTop (hκ : 0 < κ) (hS : IsSublinear S) : Tendsto (drift κ S) atTop atBot := by
  obtain ⟨C, hC⟩ := hS (κ / 2) (by positivity)
  have h : Tendsto (fun t : ℝ => C - (κ / 2) * t) atTop atBot := by
    have h1 : Tendsto (fun t : ℝ => (κ / 2) * t) atTop atTop :=
      tendsto_id.const_mul_atTop (show 0 < κ / 2 by positivity)
    simpa [sub_eq_add_neg] using tendsto_atBot_add_const_left atTop C (tendsto_neg_atTop_atBot.comp h1)
  refine tendsto_atBot_mono' _ ?_ h
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  have := (abs_le.1 (hC t)).2
  rw [abs_of_nonneg ht] at this
  unfold drift
  linarith

theorem tendsto_drift_atBot (hκ : 0 < κ) (hS : IsSublinear S) : Tendsto (drift κ S) atBot atTop := by
  obtain ⟨C, hC⟩ := hS (κ / 2) (by positivity)
  have h : Tendsto (fun t : ℝ => (κ / 2) * (-t) - C) atBot atTop :=
    tendsto_atTop_add_const_right _ _ ((tendsto_neg_atBot_atTop).const_mul_atTop (by positivity))
  refine tendsto_atTop_mono' _ ?_ h
  filter_upwards [eventually_le_atBot (0 : ℝ)] with t ht
  have := (abs_le.1 (hC t)).1
  rw [abs_of_nonpos ht] at this
  unfold drift
  linarith

/-- The running infimum is attained. -/
theorem exists_isMin_drift (hκ : 0 < κ) (hS : IsSublinear S) (t : ℝ) :
    ∃ s ≤ t, ∀ u ≤ t, drift κ S s ≤ drift κ S u := by
  obtain ⟨a, ha⟩ := eventually_atBot.1 ((tendsto_drift_atBot hκ hS).eventually_gt_atTop (drift κ S t))
  have hne : (Icc (min a t) t).Nonempty := ⟨t, min_le_right _ _, le_rfl⟩
  obtain ⟨s, hs, hmin⟩ := isCompact_Icc.exists_isMinOn hne (continuous_drift κ S).continuousOn
  refine ⟨s, hs.2, fun u hu => ?_⟩
  by_cases hua : min a t ≤ u
  · exact hmin ⟨hua, hu⟩
  · have hua' : u ≤ a := (not_le.1 hua).le.trans (min_le_left _ _)
    exact (hmin (⟨min_le_right _ _, le_rfl⟩ : t ∈ Icc (min a t) t)).trans (ha u hua').le

/-- A value that is a lower bound and attained computes the level `J_t`. -/
theorem recordLevel_eq_of {t c : ℝ} (hlb : ∀ u ≤ t, c ≤ drift κ S u) (hat : ∃ s ≤ t, drift κ S s = c) :
    recordLevel κ S t = -c := by
  unfold recordLevel
  congr 1
  obtain ⟨s, hs, hsc⟩ := hat
  have hne : Nonempty (Iic t) := ⟨⟨s, hs⟩⟩
  apply le_antisymm
  · have hb : BddBelow (range fun u : Iic t => S u - κ * u) := ⟨c, by
      rintro _ ⟨u, rfl⟩; exact hlb u u.2⟩
    exact (ciInf_le hb ⟨s, hs⟩).trans_eq hsc
  · exact le_ciInf fun u => hlb u u.2

theorem neg_drift_le_recordLevel (hκ : 0 < κ) (hS : IsSublinear S) {u t : ℝ} (hu : u ≤ t) :
    -drift κ S u ≤ recordLevel κ S t := by
  obtain ⟨s, hs, hmin⟩ := exists_isMin_drift hκ hS t
  rw [recordLevel_eq_of hmin ⟨s, hs, rfl⟩]
  exact neg_le_neg (hmin u hu)

theorem exists_recordLevel_eq (hκ : 0 < κ) (hS : IsSublinear S) (t : ℝ) :
    ∃ s ≤ t, recordLevel κ S t = -drift κ S s := by
  obtain ⟨s, hs, hmin⟩ := exists_isMin_drift hκ hS t
  exact ⟨s, hs, recordLevel_eq_of hmin ⟨s, hs, rfl⟩⟩

theorem monotone_recordLevel (hκ : 0 < κ) (hS : IsSublinear S) : Monotone (recordLevel κ S) := by
  intro t t' htt
  obtain ⟨s, hs, hJ⟩ := exists_recordLevel_eq hκ hS t
  rw [hJ]
  exact neg_drift_le_recordLevel hκ hS (hs.trans htt)

/-- The level set of the first passage has a least element. -/
theorem isLeast_firstPassage (hκ : 0 < κ) (hS : IsSublinear S) (y : ℝ) :
    IsLeast {t | S t - κ * t = -y} (firstPassage κ S y) := by
  have hX := continuous_drift κ S
  have hclosed : IsClosed {t | S t - κ * t = -y} := isClosed_eq hX continuous_const
  have hne : {t | S t - κ * t = -y}.Nonempty := by
    obtain ⟨a, ha⟩ := ((tendsto_drift_atBot hκ hS).eventually_ge_atTop (-y)).exists
    obtain ⟨b, hb⟩ := ((tendsto_drift_atTop hκ hS).eventually_le_atBot (-y)).exists
    obtain ⟨t, ht⟩ := mem_range_of_exists_le_of_exists_ge hX ⟨b, hb⟩ ⟨a, ha⟩
    exact ⟨t, ht⟩
  obtain ⟨a, ha⟩ := eventually_atBot.1 ((tendsto_drift_atBot hκ hS).eventually_gt_atTop (-y))
  have hbdd : BddBelow {t | S t - κ * t = -y} := ⟨a, fun t ht => by
    by_contra hlt
    have := ha t (not_le.1 hlt).le
    exact absurd ht (ne_of_gt this)⟩
  exact ⟨hclosed.csInf_mem hne hbdd, fun t ht => csInf_le hbdd ht⟩

theorem drift_firstPassage (hκ : 0 < κ) (hS : IsSublinear S) (y : ℝ) :
    drift κ S (firstPassage κ S y) = -y := (isLeast_firstPassage hκ hS y).1

/-- Lemma 2.J(b): `X_s > -y` before the first passage. -/
theorem drift_gt_of_lt_firstPassage (hκ : 0 < κ) (hS : IsSublinear S) {y s : ℝ} (hs : s < firstPassage κ S y) :
    -y < drift κ S s := by
  by_contra hcon
  rw [not_lt] at hcon
  obtain ⟨a, ha⟩ := eventually_atBot.1 ((tendsto_drift_atBot hκ hS).eventually_gt_atTop (-y))
  have hle : min a s ≤ s := min_le_right _ _
  have hmem : -y ∈ Icc (drift κ S s) (drift κ S (min a s)) := ⟨hcon, (ha _ (min_le_left _ _)).le⟩
  obtain ⟨u, hu, hXu⟩ := intermediate_value_Icc' hle (continuous_drift κ S).continuousOn hmem
  have := (isLeast_firstPassage hκ hS y).2 (show u ∈ {t | S t - κ * t = -y} from hXu)
  linarith [hu.2]

/-- `J_{σ_y} = y`. -/
theorem recordLevel_firstPassage (hκ : 0 < κ) (hS : IsSublinear S) (y : ℝ) :
    recordLevel κ S (firstPassage κ S y) = y := by
  have h := recordLevel_eq_of (κ := κ) (S := S) (t := firstPassage κ S y) (c := -y) (fun u hu => by
    rcases hu.lt_or_eq with hlt | rfl
    · exact (drift_gt_of_lt_firstPassage hκ hS hlt).le
    · exact (drift_firstPassage hκ hS y).ge) ⟨_, le_rfl, drift_firstPassage hκ hS y⟩
  simpa using h

/-- Lemma 2.J(b): `σ_y ≤ t ↔ y ≤ J_t`. -/
theorem firstPassage_le_iff (hκ : 0 < κ) (hS : IsSublinear S) {y t : ℝ} :
    firstPassage κ S y ≤ t ↔ y ≤ recordLevel κ S t := by
  constructor
  · intro h
    calc y = recordLevel κ S (firstPassage κ S y) := (recordLevel_firstPassage hκ hS y).symm
      _ ≤ _ := monotone_recordLevel hκ hS h
  · intro h
    by_contra hlt
    rw [not_le] at hlt
    obtain ⟨s, hs, hJ⟩ := exists_recordLevel_eq hκ hS t
    have := drift_gt_of_lt_firstPassage hκ hS (hs.trans_lt hlt)
    linarith

theorem monotone_firstPassage (hκ : 0 < κ) (hS : IsSublinear S) : Monotone (firstPassage κ S) := by
  intro y y' hy
  rw [firstPassage_le_iff hκ hS, recordLevel_firstPassage hκ hS]
  exact hy

theorem measurable_firstPassage_level (hκ : 0 < κ) (hS : IsSublinear S) : Measurable (firstPassage κ S) :=
  (monotone_firstPassage hκ hS).measurable

theorem surjective_recordLevel (hκ : 0 < κ) (hS : IsSublinear S) : Function.Surjective (recordLevel κ S) :=
  fun y => ⟨_, recordLevel_firstPassage hκ hS y⟩

theorem continuous_recordLevel (hκ : 0 < κ) (hS : IsSublinear S) : Continuous (recordLevel κ S) :=
  (monotone_recordLevel hκ hS).continuous_of_surjective (surjective_recordLevel hκ hS)

theorem recordMeasure_eq (hκ : 0 < κ) (hS : IsSublinear S) :
    recordMeasure κ S = (monotone_recordLevel hκ hS).stieltjesFunction.measure := by
  unfold recordMeasure
  simp only [monotone_recordLevel hκ hS, ↓reduceDIte]

theorem recordMeasure_Ioc (hκ : 0 < κ) (hS : IsSublinear S) (a b : ℝ) :
    recordMeasure κ S (Ioc a b) = ENNReal.ofReal (recordLevel κ S b - recordLevel κ S a) := by
  have hr : ∀ x, Function.rightLim (recordLevel κ S) x = recordLevel κ S x := fun x =>
    rightLim_eq_of_tendsto
      (((continuous_recordLevel hκ hS).tendsto x).mono_left nhdsWithin_le_nhds)
  rw [recordMeasure_eq hκ hS, StieltjesFunction.measure_Ioc, Monotone.stieltjesFunction_eq, Monotone.stieltjesFunction_eq,
    hr, hr]

/-- The preimage of a window under `σ`. -/
theorem firstPassage_preimage_Ioc (hκ : 0 < κ) (hS : IsSublinear S) (a b : ℝ) :
    firstPassage κ S ⁻¹' Ioc a b = Ioc (recordLevel κ S a) (recordLevel κ S b) := by
  ext y
  simp only [mem_preimage, mem_Ioc, firstPassage_le_iff hκ hS]
  rw [← not_le (a := firstPassage κ S y), firstPassage_le_iff hκ hS, not_le]

/-- Lemma 2.J(c): `ν` is the image of Lebesgue measure under `y ↦ σ_y`. -/
theorem recordMeasure_eq_map (hκ : 0 < κ) (hS : IsSublinear S) :
    recordMeasure κ S = (volume : Measure ℝ).map (firstPassage κ S) := by
  have hfin : IsLocallyFiniteMeasure (recordMeasure κ S) := by
    rw [recordMeasure_eq hκ hS]; infer_instance
  refine Measure.ext_of_Ioc _ _ fun a b _ => ?_
  rw [recordMeasure_Ioc hκ hS, Measure.map_apply (measurable_firstPassage_level hκ hS) measurableSet_Ioc,
    firstPassage_preimage_Ioc hκ hS, Real.volume_Ioc]

/-- `ν` is locally finite. -/
theorem isLocallyFinite_recordMeasure (hκ : 0 < κ) (hS : IsSublinear S) : IsLocallyFiniteMeasure (recordMeasure κ S) := by
  rw [recordMeasure_eq hκ hS]; infer_instance

/-! ### Shift covariance -/

theorem pathShift_apply (t u : ℝ) (S : C(ℝ, ℝ)) : pathShift t S u = S (t + u) - S t := rfl

theorem pathShift_pathShift (u v : ℝ) (S : C(ℝ, ℝ)) : pathShift u (pathShift v S) = pathShift (v + u) S := by
  ext w
  simp only [pathShift_apply, add_assoc]
  ring

theorem pathShift_apply_zero (t : ℝ) (S : C(ℝ, ℝ)) : pathShift t S 0 = 0 := by
  simp [pathShift_apply]

theorem IsSublinear.pathShift (hS : IsSublinear S) (r : ℝ) : IsSublinear (pathShift r S) := by
  intro ε hε
  obtain ⟨C, hC⟩ := hS ε hε
  refine ⟨ε * |r| + C + |S r|, fun u => ?_⟩
  rw [pathShift_apply]
  have h1 := hC (r + u)
  have h2 : |r + u| ≤ |r| + |u| := abs_add_le r u
  have h3 : |S (r + u) - S r| ≤ |S (r + u)| + |S r| := abs_sub _ _
  nlinarith

/-- Lemma 2.J(a). -/
theorem drift_pathShift (r u : ℝ) (S : C(ℝ, ℝ)) :
    drift κ (pathShift r S) u = drift κ S (r + u) - drift κ S r := by
  simp only [drift, pathShift_apply]
  ring

/-- Lemma 2.J(a): `J` under a shift. -/
theorem recordLevel_pathShift (hκ : 0 < κ) (hS : IsSublinear S) (r u : ℝ) :
    recordLevel κ (pathShift r S) u = recordLevel κ S (r + u) + drift κ S r := by
  obtain ⟨s, hs, hmin⟩ := exists_isMin_drift hκ hS (r + u)
  have h := recordLevel_eq_of (κ := κ) (S := pathShift r S) (t := u) (c := drift κ S s - drift κ S r)
    (fun v hv => by
      rw [drift_pathShift]
      linarith [hmin (r + v) (by linarith)])
    ⟨s - r, by linarith, by rw [drift_pathShift]; simp⟩
  rw [h, recordLevel_eq_of hmin ⟨s, hs, rfl⟩]
  ring

/-- Lemma 2.J(a): the first passage under a shift. -/
theorem firstPassage_pathShift (hκ : 0 < κ) (hS : IsSublinear S) (r y : ℝ) :
    firstPassage κ (pathShift r S) y = firstPassage κ S (y - drift κ S r) - r := by
  have hl := isLeast_firstPassage hκ hS (y - drift κ S r)
  have hl' := isLeast_firstPassage hκ (hS.pathShift r) y
  apply hl'.unique
  constructor
  · show drift κ (pathShift r S) _ = -y
    rw [drift_pathShift, add_sub_cancel, drift_firstPassage hκ hS]
    ring
  · intro t ht
    have ht' : drift κ (pathShift r S) t = -y := ht
    rw [drift_pathShift] at ht'
    have := hl.2 (show r + t ∈ {t | S t - κ * t = -(y - drift κ S r)} by
      show drift κ S (r + t) = _
      linarith)
    linarith

/-- The recentring `R_y S = θ_{σ_y} S`. -/
noncomputable def recenter (κ y : ℝ) (S : C(ℝ, ℝ)) : C(ℝ, ℝ) := pathShift (firstPassage κ S y) S

theorem IsSublinear.recenter (hS : IsSublinear S) (y : ℝ) : IsSublinear (recenter κ y S) := hS.pathShift _

/-- Lemma 2.J(e): `R_a θ_{σ_y} = θ_{σ_{y+a}}`. -/
theorem recenter_recenter (hκ : 0 < κ) (hS : IsSublinear S) (a y : ℝ) :
    recenter κ a (recenter κ y S) = recenter κ (y + a) S := by
  unfold recenter
  rw [pathShift_pathShift, firstPassage_pathShift hκ hS, drift_firstPassage hκ hS]
  congr 1
  rw [sub_neg_eq_add, add_comm a y]
  ring

/-- Lemma 2.J(d): at a first passage, the path stays strictly above its value before that time; that is, `θ_{σ_y} S ∈ Γ`. -/
theorem recenter_pos (hκ : 0 < κ) (hS : IsSublinear S) (y : ℝ) {u : ℝ} (hu : u < 0) :
    0 < recenter κ y S u - κ * u := by
  have h := drift_gt_of_lt_firstPassage hκ hS (y := y) (s := firstPassage κ S y + u) (by linarith)
  have h0 := drift_firstPassage hκ hS y
  have hd := drift_pathShift (κ := κ) (firstPassage κ S y) u S
  have : recenter κ y S u - κ * u = drift κ (pathShift (firstPassage κ S y) S) u := rfl
  rw [this, hd, h0]
  linarith

/-- The image formula for a window: `∫_{(a,b]} G dν = ∫_{J_a}^{J_b} G(σ_y) dy`, as the measure of a set. -/
theorem recordMeasure_window (hκ : 0 < κ) (hS : IsSublinear S) {A : Set ℝ} (hA : MeasurableSet A) :
    recordMeasure κ S A = volume (firstPassage κ S ⁻¹' A) := by
  rw [recordMeasure_eq_map hκ hS, Measure.map_apply (measurable_firstPassage_level hκ hS) hA]

/-- Lemma 2.J(a): `ν_{θ_r ω}(A) = ν_ω(r + A)`. -/
theorem recordMeasure_pathShift (hκ : 0 < κ) (hS : IsSublinear S) (r : ℝ) :
    recordMeasure κ (pathShift r S) = (recordMeasure κ S).map (fun t => t - r) := by
  have hfin := isLocallyFinite_recordMeasure hκ (hS.pathShift r)
  refine Measure.ext_of_Ioc _ _ fun a b _ => ?_
  rw [recordMeasure_Ioc hκ (hS.pathShift r), Measure.map_apply (by fun_prop) measurableSet_Ioc]
  have : (fun t => t - r) ⁻¹' Ioc a b = Ioc (r + a) (r + b) := by
    ext t; simp only [mem_preimage, mem_Ioc]; constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  rw [this, recordMeasure_Ioc hκ hS, recordLevel_pathShift hκ hS, recordLevel_pathShift hκ hS]
  congr 1
  ring

end Cone
end GMCTilings
