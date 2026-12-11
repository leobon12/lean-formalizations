import ParameterizedWalk.Path.InterpolationMeasurable

/-!
# The exit time `τ^n_U` of the interpolated walk is a measurable functional of the trajectory (PW-WP4A)

Blueprint W1 Setup 1.4(e): `τ^n_U = inf {t ≥ 0 : X^n_t ∉ U ∪ {∞}}` for the UNMODIFIED interpolated walk (anchor
`interpolatedExitTime`); passages through `∞` do not count. For the "every version" form of (1.16)/(1.17)
(ruling W16) the stopped path `walkPath` must be a.e. measurable for every version, and its law must not
depend on the version or on the walk family. Here, for an open `U`:

* on a closed holding interval `[s, t]` a continuous interpolating path is the affine piece
  (`InterpolatesOn.apply_eq_of_mem_Icc`), so the first exit inside it is `s + (t - s) θ*`, with
  `θ* = segmentExitParam U a b` the first parameter at which the segment `[a, b]` leaves `U`; `θ*` is a
  measurable function of `(a, b)` (`measurable_segmentExitParam`: its sublevel sets are closed, as
  projections along a compact parameter interval);
* the holding interval through a dyadic time `q`, and the vertex that follows it, are limits of the dyadic
  approximations (`entryLimit`, `exitLimit`, `nextLimit`), hence measurable functionals of the trajectory;
* every holding interval contains a dyadic time, so `τ^n_U = ⨅_q exitCandidate q =: exitTimeLimit`
  (`interpolatedExitTime_eq_exitTimeLimit`) for every regular trajectory with a continuous interpolation;
  `exitTimeLimit` is measurable for the product (cylinder) σ-algebra (`measurable_exitTimeLimit`).

Consequences: `aemeasurable_interpolatedExitTime`, `aemeasurable_stoppedVersion`, and the **law transfer for
the stopped versions** `map_stoppedVersion_eq` (the joint law of a version and the exit time is the image
of the trajectory law under a measurable map).
-/

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal

namespace ParameterizedWalk

open BouRabeeGwynne

variable {d : ℕ} {V : Type*}

/-! ## Interpolating paths on closed holding intervals -/

/-- A continuous path interpolating `x` is affine on the closed holding interval `[s, t]`, including its
right end. -/
theorem InterpolatesOn.apply_eq_of_mem_Icc {pos : V → Euc d} {x : ℝ≥0 → Option V}
    {y : ℝ≥0 → Euc d} (hint : InterpolatesOn pos x y) (hy : Continuous y) {v w : V}
    {s t r : ℝ≥0} (hI : IsHoldingInterval x v w s t) (hr : r ∈ Icc s t) :
    y r = affinePiece (pos v) (pos w) s t r := by
  have h : EqOn y (fun r => affinePiece (pos v) (pos w) s t r) (Icc s t) :=
    EqOn.of_subset_closure (s := Ico s t) (fun r hr => hint v w s t hI r hr) hy.continuousOn
      (continuous_affinePiece _ _ _ _).continuousOn Ico_subset_Icc_self
      (by rw [closure_Ico hI.lt.ne])
  exact h hr

/-! ## The first exit of a segment -/

section Segment

variable {U : Set (Euc d)}

/-- The segment from `a` to `b` is somewhere outside `U`. -/
def SegmentLeaves (U : Set (Euc d)) (a b : Euc d) : Prop :=
  ∃ θ : ℝ≥0, θ ≤ 1 ∧ AffineMap.lineMap a b (θ : ℝ) ∉ U

/-- The first parameter `θ ∈ [0, 1]` at which the segment from `a` to `b` is outside `U` (junk `0` if
there is none). -/
noncomputable def segmentExitParam (U : Set (Euc d)) (a b : Euc d) : ℝ≥0 :=
  sInf {θ : ℝ≥0 | θ ≤ 1 ∧ AffineMap.lineMap a b (θ : ℝ) ∉ U}

lemma segmentExitParam_le {a b : Euc d} {θ : ℝ≥0} (hθ : θ ≤ 1)
    (hθU : AffineMap.lineMap a b (θ : ℝ) ∉ U) : segmentExitParam U a b ≤ θ :=
  csInf_le (OrderBot.bddBelow _) ⟨hθ, hθU⟩

lemma continuous_lineMap_prod {X : Type*} [TopologicalSpace X] {a b : X → Euc d} {θ : X → ℝ}
    (ha : Continuous a) (hb : Continuous b) (hθ : Continuous θ) :
    Continuous fun z => AffineMap.lineMap (a z) (b z) (θ z) := by
  simp only [AffineMap.lineMap_apply_module']
  fun_prop

lemma isClosed_segmentHitSet (hU : IsOpen U) (a b : Euc d) :
    IsClosed {θ : ℝ≥0 | θ ≤ 1 ∧ AffineMap.lineMap a b (θ : ℝ) ∉ U} :=
  isClosed_Iic.inter (hU.isClosed_compl.preimage
    (continuous_lineMap_prod continuous_const continuous_const NNReal.continuous_coe))

/-- The first exit parameter is attained. -/
lemma segmentExitParam_mem (hU : IsOpen U) {a b : Euc d} (h : SegmentLeaves U a b) :
    segmentExitParam U a b ≤ 1 ∧ AffineMap.lineMap a b (segmentExitParam U a b : ℝ) ∉ U := by
  obtain ⟨θ, hθ⟩ := h
  exact (isClosed_segmentHitSet hU a b).csInf_mem ⟨θ, hθ⟩ (OrderBot.bddBelow _)

/-- The pairs `(a, b)` whose segment leaves `U` at a parameter `≤ c` form a closed set (projection along
the compact interval `[0, c]`). -/
lemma isClosed_setOf_exists_lineMap_notMem (hU : IsOpen U) (c : ℝ≥0) :
    IsClosed {p : Euc d × Euc d | ∃ θ : ℝ≥0, θ ≤ c ∧ AffineMap.lineMap p.1 p.2 (θ : ℝ) ∉ U} := by
  have hK : IsClosed {q : (Euc d × Euc d) × Icc (0 : ℝ≥0) c |
      AffineMap.lineMap q.1.1 q.1.2 (((q.2 : ℝ≥0)) : ℝ) ∉ U} :=
    hU.isClosed_compl.preimage (continuous_lineMap_prod (by fun_prop) (by fun_prop)
      (NNReal.continuous_coe.comp (continuous_subtype_val.comp continuous_snd)))
  have himg := isClosedMap_fst_of_compactSpace _ hK
  convert himg using 1
  ext p
  constructor
  · rintro ⟨θ, hθ, hθU⟩
    exact ⟨(p, ⟨θ, zero_le, hθ⟩), hθU, rfl⟩
  · rintro ⟨q, hq, rfl⟩
    exact ⟨q.2, q.2.2.2, hq⟩

lemma measurableSet_segmentLeaves (hU : IsOpen U) :
    MeasurableSet {p : Euc d × Euc d | SegmentLeaves U p.1 p.2} :=
  (isClosed_setOf_exists_lineMap_notMem hU 1).measurableSet

/-- **The first exit parameter of a segment is a measurable function of its end points.** -/
theorem measurable_segmentExitParam (hU : IsOpen U) :
    Measurable fun p : Euc d × Euc d => segmentExitParam U p.1 p.2 := by
  refine measurable_of_Iic fun γ => ?_
  have hset : (fun p : Euc d × Euc d => segmentExitParam U p.1 p.2) ⁻¹' Iic γ =
      {p | SegmentLeaves U p.1 p.2}ᶜ ∪
        {p | ∃ θ : ℝ≥0, θ ≤ min γ 1 ∧ AffineMap.lineMap p.1 p.2 (θ : ℝ) ∉ U} := by
    ext p
    simp only [mem_preimage, mem_Iic, mem_union, mem_compl_iff, mem_ofPred_eq]
    constructor
    · intro hle
      by_cases hS : SegmentLeaves U p.1 p.2
      · right
        obtain ⟨h1, h2⟩ := segmentExitParam_mem hU hS
        exact ⟨_, le_min hle h1, h2⟩
      · exact Or.inl hS
    · rintro (hS | ⟨θ, hθ, hθU⟩)
      · have hempty : {θ : ℝ≥0 | θ ≤ 1 ∧ AffineMap.lineMap p.1 p.2 (θ : ℝ) ∉ U} = ∅ := by
          refine eq_empty_of_forall_notMem fun θ hθ => hS ⟨θ, hθ.1, hθ.2⟩
        rw [segmentExitParam, hempty, NNReal.sInf_empty]
        exact zero_le
      · exact (segmentExitParam_le (hθ.trans (min_le_right _ _)) hθU).trans
          (hθ.trans (min_le_left _ _))
  rw [hset]
  exact (measurableSet_segmentLeaves hU).compl.union
    (isClosed_setOf_exists_lineMap_notMem hU _).measurableSet

end Segment

/-! ## The holding interval through a time, as limits -/

/-- The left end of the holding interval through `r`, as the limit of the approximate entry times. -/
noncomputable def entryLimit (x : ℝ≥0 → Option V) (r : ℝ≥0) : ℝ≥0 :=
  limUnder atTop fun n => entryTime x n r

/-- The right end of the holding interval through `r`, as the limit of the approximate exit times. -/
noncomputable def exitLimit (x : ℝ≥0 → Option V) (r : ℝ≥0) : ℝ≥0 :=
  limUnder atTop fun n => dyadic n (exitIndex x n r)

/-- The position of the vertex following the holding interval through `r`, as a limit. -/
noncomputable def nextLimit (pos : V → Euc d) (x : ℝ≥0 → Option V) (r : ℝ≥0) : Euc d :=
  limUnder atTop fun n => posAt pos (x (dyadic n (exitIndex x n r)))

section Limits

variable {x : ℝ≥0 → Option V} {v w : V} {s t r : ℝ≥0}

lemma entryLimit_eq (hreg : RightRegular x) (hI : IsHoldingInterval x v w s t) (hmem : r ∈ Ico s t) :
    entryLimit x r = s :=
  (tendsto_entryTime_of_isHoldingInterval hreg hI hmem).limUnder_eq

lemma exitLimit_eq (hreg : RightRegular x) (hI : IsHoldingInterval x v w s t) (hmem : r ∈ Ico s t) :
    exitLimit x r = t :=
  (tendsto_exitTime_of_isHoldingInterval hreg hI hmem).limUnder_eq

lemma nextLimit_eq (pos : V → Euc d) (hreg : RightRegular x) (hI : IsHoldingInterval x v w s t)
    (hmem : r ∈ Ico s t) : nextLimit pos x r = pos w := by
  refine Tendsto.limUnder_eq (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_exitIndex_of_isHoldingInterval hreg hI hmem one_pos] with n hn
  rw [hn.2.2, posAt_some]

end Limits

/-! ## The exit time as a functional of the trajectory -/

open Classical in
/-- The candidate exit time at the time `r`: the first exit from `U` of the affine piece on the closed
holding interval through `r` (`⊤` if it stays in `U`, or if `r` is an `∞`-time). -/
noncomputable def exitCandidate (pos : V → Euc d) (U : Set (Euc d)) (x : ℝ≥0 → Option V)
    (r : ℝ≥0) : ℝ≥0∞ :=
  if (x r).isSome ∧ SegmentLeaves U (posAt pos (x r)) (nextLimit pos x r) then
    ((entryLimit x r + (exitLimit x r - entryLimit x r) *
      segmentExitParam U (posAt pos (x r)) (nextLimit pos x r) : ℝ≥0) : ℝ≥0∞)
  else ⊤

/-- The exit time as a countable infimum of candidates at the dyadic times. -/
noncomputable def exitTimeLimit (pos : V → Euc d) (U : Set (Euc d)) (x : ℝ≥0 → Option V) : ℝ≥0∞ :=
  ⨅ n : ℕ, ⨅ k : ℕ, exitCandidate pos U x (dyadic n k)

/-- **The exit time of the unmodified interpolated walk is `exitTimeLimit`** for every regular
trajectory with a continuous interpolation, `U` open. -/
theorem interpolatedExitTime_eq_exitTimeLimit {pos : V → Euc d} {U : Set (Euc d)} (hU : IsOpen U)
    {x : ℝ≥0 → Option V} (hx : IsRegularTrajectory x) {y : ℝ≥0 → Euc d} (hy : Continuous y)
    (hint : InterpolatesOn pos x y) :
    interpolatedExitTime pos U x = exitTimeLimit pos U x := by
  rw [interpolatedExitTime_eq_of_interpolatesOn hint hx.hold U]
  apply le_antisymm
  · -- every finite candidate is an exit time
    refine le_iInf fun n => le_iInf fun k => ?_
    unfold exitCandidate
    split_ifs with hc
    · obtain ⟨hsome, hleaves⟩ := hc
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hsome
      obtain ⟨w, s, t, hI, hmem⟩ := hx.hold _ v hv
      rw [hv, posAt_some, nextLimit_eq pos hx.rightRegular hI hmem] at hleaves ⊢
      rw [entryLimit_eq hx.rightRegular hI hmem, exitLimit_eq hx.rightRegular hI hmem]
      obtain ⟨hθ1, hθU⟩ := segmentExitParam_mem hU hleaves
      set θ := segmentExitParam U (pos v) (pos w) with hθdef
      have hst : s ≤ t := hI.lt.le
      have hsr : s ≤ s + (t - s) * θ := le_self_add
      have hrt : s + (t - s) * θ ≤ t := by
        calc s + (t - s) * θ ≤ s + (t - s) * 1 := by gcongr
          _ = t := by rw [mul_one, add_tsub_cancel_of_le hst]
      have hpar : (((s + (t - s) * θ : ℝ≥0) : ℝ) - s) / ((t : ℝ) - s) = (θ : ℝ) := by
        have hts : (t : ℝ) - s ≠ 0 := sub_ne_zero.2 (NNReal.coe_lt_coe.2 hI.lt).ne'
        rw [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_sub hst]
        field_simp
        ring
      have hyr : y (s + (t - s) * θ) = AffineMap.lineMap (pos v) (pos w) (θ : ℝ) := by
        rw [hint.apply_eq_of_mem_Icc hy hI ⟨hsr, hrt⟩, affinePiece, hpar]
      have hxr : x (s + (t - s) * θ) ≠ none := by
        rcases eq_or_lt_of_le hrt with h | h
        · rw [h, hI.eq_some_right]
          exact Option.some_ne_none w
        · rw [hI.eq_some ⟨hsr, h⟩]
          exact Option.some_ne_none v
      exact iInf₂_le (s + (t - s) * θ) ⟨hxr, by rw [hyr]; exact hθU⟩
    · exact le_top
  · -- every exit time bounds a candidate
    refine le_iInf₂ fun t ht => ?_
    obtain ⟨hxt, hyt⟩ := ht
    obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 hxt
    obtain ⟨w, s, t', hI, hmem⟩ := hx.hold t v hv
    obtain ⟨n, k, hk1, hk2⟩ : ∃ n k, s < dyadic n k ∧ dyadic n k < t' :=
      let ⟨n, hn⟩ := (eventually_exists_dyadic_mem hI.lt).exists
      ⟨n, hn⟩
    have hqmem : dyadic n k ∈ Ico s t' := ⟨hk1.le, hk2⟩
    have hq : x (dyadic n k) = some v := hI.eq_some hqmem
    refine iInf_le_of_le n (iInf_le_of_le k ?_)
    have hst' : s ≤ t' := hI.lt.le
    set θ : ℝ≥0 := (t - s) / (t' - s) with hθdef
    have hts' : (t' : ℝ) - s ≠ 0 := sub_ne_zero.2 (NNReal.coe_lt_coe.2 hI.lt).ne'
    have hθ1 : θ ≤ 1 := by
      rw [hθdef]
      refine div_le_one_of_le₀ ?_ zero_le
      exact tsub_le_tsub_right hmem.2.le s
    have hθcoe : (θ : ℝ) = ((t : ℝ) - s) / ((t' : ℝ) - s) := by
      rw [hθdef, NNReal.coe_div, NNReal.coe_sub hmem.1, NNReal.coe_sub hst']
    have hline : AffineMap.lineMap (pos v) (pos w) (θ : ℝ) = y t := by
      rw [hθcoe, hint v w s t' hI t hmem]
      rfl
    have hθU : AffineMap.lineMap (pos v) (pos w) (θ : ℝ) ∉ U := by
      rw [hline]
      exact hyt
    have hleaves : SegmentLeaves U (pos v) (pos w) := ⟨θ, hθ1, hθU⟩
    have hcond : (x (dyadic n k)).isSome ∧ SegmentLeaves U (posAt pos (x (dyadic n k)))
        (nextLimit pos x (dyadic n k)) := by
      rw [hq, posAt_some, nextLimit_eq pos hx.rightRegular hI hqmem]
      exact ⟨rfl, hleaves⟩
    unfold exitCandidate
    rw [ite_eq_left hcond, hq, posAt_some, nextLimit_eq pos hx.rightRegular hI hqmem,
      entryLimit_eq hx.rightRegular hI hqmem, exitLimit_eq hx.rightRegular hI hqmem]
    have hle : segmentExitParam U (pos v) (pos w) ≤ θ := segmentExitParam_le hθ1 hθU
    have hpos : t' - s ≠ 0 := (tsub_pos_of_lt hI.lt).ne'
    have hcalc : s + (t' - s) * θ = t := by
      rw [hθdef, mul_div_cancel₀ _ hpos, add_tsub_cancel_of_le hmem.1]
    rw [ENNReal.coe_le_coe, ← hcalc]
    gcongr

/-! ## Measurability -/

section Measurability

open ReflectedWalk

variable [Countable V]

lemma measurable_entryLimit (r : ℝ≥0) :
    Measurable fun x : ℝ≥0 → Option V => entryLimit x r := by
  have hm : ∀ n, Measurable fun x : ℝ≥0 → Option V => entryTime x n r := fun n =>
    measurable_entryTime (fun t (x : ℝ≥0 → Option V) => x t) (fun t => measurable_pi_apply t) n r
  exact (StronglyMeasurable.limUnder (l := atTop) fun n => (hm n).stronglyMeasurable).measurable

lemma measurable_exitLimit (r : ℝ≥0) :
    Measurable fun x : ℝ≥0 → Option V => exitLimit x r := by
  have hm : ∀ n, Measurable fun x : ℝ≥0 → Option V => dyadic n (exitIndex x n r) := fun n =>
    (measurable_from_nat (f := fun k : ℕ => dyadic n k)).comp
      (measurable_exitIndex (fun t (x : ℝ≥0 → Option V) => x t) (fun t => measurable_pi_apply t) n r)
  exact (StronglyMeasurable.limUnder (l := atTop) fun n => (hm n).stronglyMeasurable).measurable

lemma measurable_nextLimit (pos : V → Euc d) (r : ℝ≥0) :
    Measurable fun x : ℝ≥0 → Option V => nextLimit pos x r := by
  have hm : ∀ n, Measurable fun x : ℝ≥0 → Option V =>
      posAt pos (x (dyadic n (exitIndex x n r))) := fun n =>
    (measurable_posAt pos).comp
      (measurable_exitValue (fun t (x : ℝ≥0 → Option V) => x t) (fun t => measurable_pi_apply t) n r)
  exact (StronglyMeasurable.limUnder (l := atTop) fun n => (hm n).stronglyMeasurable).measurable

lemma measurable_exitCandidate (pos : V → Euc d) {U : Set (Euc d)} (hU : IsOpen U) (r : ℝ≥0) :
    Measurable fun x : ℝ≥0 → Option V => exitCandidate pos U x r := by
  have hpair : Measurable fun x : ℝ≥0 → Option V => (posAt pos (x r), nextLimit pos x r) :=
    ((measurable_posAt pos).comp (measurable_pi_apply r)).prodMk (measurable_nextLimit pos r)
  have hpi : Measurable fun x : ℝ≥0 → Option V => x r := measurable_pi_apply r
  have hsome : MeasurableSet {x : ℝ≥0 → Option V | (x r).isSome = true} :=
    hpi (measurableSet_option {o : Option V | o.isSome = true})
  have hleaves : MeasurableSet {x : ℝ≥0 → Option V |
      SegmentLeaves U (posAt pos (x r)) (nextLimit pos x r)} :=
    hpair (measurableSet_segmentLeaves hU)
  have hset : MeasurableSet {x : ℝ≥0 → Option V |
      (x r).isSome = true ∧ SegmentLeaves U (posAt pos (x r)) (nextLimit pos x r)} :=
    hsome.inter hleaves
  have hparam : Measurable fun x : ℝ≥0 → Option V =>
      segmentExitParam U (posAt pos (x r)) (nextLimit pos x r) := by
    -- composing in a `have` avoids an expensive higher-order unification with the goal
    have h := (measurable_segmentExitParam hU).comp hpair
    exact h
  have hsub : Measurable fun x : ℝ≥0 → Option V => exitLimit x r - entryLimit x r :=
    (measurable_exitLimit r).sub (measurable_entryLimit r)
  have hval : Measurable fun x : ℝ≥0 → Option V => ((entryLimit x r + (exitLimit x r -
      entryLimit x r) * segmentExitParam U (posAt pos (x r)) (nextLimit pos x r) : ℝ≥0) : ℝ≥0∞) :=
    ((measurable_entryLimit r).add (hsub.mul hparam)).coe_nnreal_ennreal
  unfold exitCandidate
  exact Measurable.ite hset hval measurable_const

/-- **`exitTimeLimit` is measurable** for the product (cylinder) σ-algebra of the trajectories. -/
theorem measurable_exitTimeLimit (pos : V → Euc d) {U : Set (Euc d)} (hU : IsOpen U) :
    Measurable (exitTimeLimit pos U : (ℝ≥0 → Option V) → ℝ≥0∞) :=
  Measurable.iInf fun n => Measurable.iInf fun k => measurable_exitCandidate pos hU (dyadic n k)

end Measurability

/-! ## Processes: a.e. measurability and law transfer of the stopped versions -/

section Processes

open ReflectedWalk

variable {Ω : Type*} [MeasurableSpace Ω]

/-- For a regular trajectory with a continuous interpolation, the exit time is `exitTimeLimit`. -/
theorem ae_interpolatedExitTime_eq {P : Measure Ω} {pos : V → Euc d} {U : Set (Euc d)}
    (hU : IsOpen U) {X : ℝ≥0 → Ω → Option V} {Y : Ω → C(ℝ≥0, Euc d)}
    (hin : ∀ᵐ ω ∂P, IsRegularTrajectory (fun t => X t ω) ∧
      InterpolatesOn pos (fun t => X t ω) (Y ω)) :
    (fun ω => interpolatedExitTime pos U (fun t => X t ω)) =ᵐ[P]
      fun ω => exitTimeLimit pos U (fun t => X t ω) := by
  filter_upwards [hin] with ω hω
  exact interpolatedExitTime_eq_exitTimeLimit hU hω.1 (Y ω).continuous hω.2

variable [Countable V]

/-- **The exit time `τ^n_U` of the interpolated walk is a.e. measurable.** -/
theorem aemeasurable_interpolatedExitTime {P : Measure Ω} {pos : V → Euc d} {U : Set (Euc d)}
    (hU : IsOpen U) {X : ℝ≥0 → Ω → Option V} (hX : ∀ t, Measurable (X t))
    {Y : Ω → C(ℝ≥0, Euc d)}
    (hin : ∀ᵐ ω ∂P, IsRegularTrajectory (fun t => X t ω) ∧
      InterpolatesOn pos (fun t => X t ω) (Y ω)) :
    AEMeasurable (fun ω => interpolatedExitTime pos U (fun t => X t ω)) P := by
  have htraj : Measurable fun ω (t : ℝ≥0) => X t ω := measurable_pi_iff.2 hX
  exact ⟨_, (measurable_exitTimeLimit pos hU).comp htraj, ae_interpolatedExitTime_eq hU hin⟩

/-- **The stopped version `t ↦ Y_{t ∧ τ^n_U}` is a.e. measurable** (the measurability clause of the
"every version" form, ruling W16). -/
theorem aemeasurable_stoppedVersion {P : Measure Ω} {pos : V → Euc d} {U : Set (Euc d)}
    (hU : IsOpen U) {X : ℝ≥0 → Ω → Option V} (hX : ∀ t, Measurable (X t))
    {Y : Ω → C(ℝ≥0, Euc d)}
    (hin : ∀ᵐ ω ∂P, IsRegularTrajectory (fun t => X t ω) ∧
      InterpolatesOn pos (fun t => X t ω) (Y ω)) :
    AEMeasurable (fun ω => (⟨stopAt (Y ω) (interpolatedExitTime pos U (fun t => X t ω))⟩ :
      PathSpace d)) P :=
  PathSpace.measurable_mk.comp_aemeasurable (aemeasurable_stopAt_comp
    (aemeasurable_of_interpolatesOn P pos X hX Y hin) (aemeasurable_interpolatedExitTime hU hX hin))

/-- The σ-algebra of `C(ℝ≥0, Euc d) × [0, ∞]` is pulled back from `(ℝ≥0 → Euc d) × [0, ∞]`. -/
theorem measurableSpace_prod_eq_comap_coeFn :
    (inferInstance : MeasurableSpace (C(ℝ≥0, Euc d) × ℝ≥0∞)) =
      MeasurableSpace.comap (Prod.map (fun f : C(ℝ≥0, Euc d) => ⇑f) id)
        (inferInstance : MeasurableSpace ((ℝ≥0 → Euc d) × ℝ≥0∞)) := by
  change (inferInstance : MeasurableSpace C(ℝ≥0, Euc d)).prod
      (inferInstance : MeasurableSpace ℝ≥0∞) =
    MeasurableSpace.comap (Prod.map (fun f : C(ℝ≥0, Euc d) => ⇑f) id)
      ((MeasurableSpace.pi : MeasurableSpace (ℝ≥0 → Euc d)).prod
        (inferInstance : MeasurableSpace ℝ≥0∞))
  rw [MeasurableSpace.comap_prodMap, MeasurableSpace.comap_id,
    ← continuousMap_measurableSpace_eq_comap_coeFn]

/-- A measure on `C(ℝ≥0, Euc d) × [0, ∞]` is determined by its image in `(ℝ≥0 → Euc d) × [0, ∞]`. -/
theorem measure_prod_eq_of_map_eq {μ ν : Measure (C(ℝ≥0, Euc d) × ℝ≥0∞)}
    (h : μ.map (Prod.map (fun f : C(ℝ≥0, Euc d) => ⇑f) id) =
      ν.map (Prod.map (fun f : C(ℝ≥0, Euc d) => ⇑f) id)) : μ = ν := by
  have hmeas : Measurable (Prod.map (fun f : C(ℝ≥0, Euc d) => ⇑f) (id : ℝ≥0∞ → ℝ≥0∞)) :=
    measurable_coeFn.prodMap measurable_id
  ext S hS
  have hS' : MeasurableSet[MeasurableSpace.comap (Prod.map (fun f : C(ℝ≥0, Euc d) => ⇑f) id)
      (inferInstance : MeasurableSpace ((ℝ≥0 → Euc d) × ℝ≥0∞))] S := by
    rw [← measurableSpace_prod_eq_comap_coeFn]
    exact hS
  obtain ⟨T, hT, rfl⟩ := MeasurableSpace.measurableSet_comap.1 hS'
  rw [← Measure.map_apply hmeas hT, ← Measure.map_apply hmeas hT, h]

/-- The joint law of a continuous version and the exit time, seen in `(ℝ≥0 → Euc d) × [0, ∞]`, is the
image of the trajectory law. -/
theorem map_version_exitTime_eq {P : Measure Ω} {pos : V → Euc d} {U : Set (Euc d)}
    (hU : IsOpen U) {X : ℝ≥0 → Ω → Option V} (hX : ∀ t, Measurable (X t))
    {Y : Ω → C(ℝ≥0, Euc d)}
    (hin : ∀ᵐ ω ∂P, IsRegularTrajectory (fun t => X t ω) ∧
      InterpolatesOn pos (fun t => X t ω) (Y ω)) :
    (P.map fun ω => (Y ω, interpolatedExitTime pos U (fun t => X t ω))).map
        (Prod.map (fun f : C(ℝ≥0, Euc d) => ⇑f) id) =
      (P.map fun ω t => X t ω).map
        (fun x => (interpolationLimit pos x, exitTimeLimit pos U x)) := by
  have htraj : Measurable fun ω (t : ℝ≥0) => X t ω := measurable_pi_iff.2 hX
  have hpair : AEMeasurable (fun ω => (Y ω, interpolatedExitTime pos U (fun t => X t ω))) P :=
    (aemeasurable_of_interpolatesOn P pos X hX Y hin).prodMk
      (aemeasurable_interpolatedExitTime hU hX hin)
  have hΦ : Measurable fun x : ℝ≥0 → Option V => (interpolationLimit pos x, exitTimeLimit pos U x) :=
    (measurable_interpolationLimit pos).prodMk (measurable_exitTimeLimit pos hU)
  rw [AEMeasurable.map_map_of_aemeasurable
      (measurable_coeFn.prodMap measurable_id).aemeasurable hpair, Measure.map_map hΦ htraj]
  refine Measure.map_congr ?_
  filter_upwards [ae_coeFn_eq_interpolationLimit hin, ae_interpolatedExitTime_eq hU hin]
    with ω h1 h2
  simp only [Function.comp_apply, Prod.map_apply, id_eq]
  rw [h1, h2]

/-- **Law transfer for the stopped versions** (ruling W16). Two processes with the same trajectory law,
each with a continuous version of its interpolation (on almost surely regular trajectories), have the same
law of `t ↦ Y_{t ∧ τ^n_U}` on `C([0,∞), ℝ^d)`, for `U` open. -/
theorem map_stoppedVersion_eq {Ω' : Type*} [MeasurableSpace Ω'] {P : Measure Ω}
    {P' : Measure Ω'} {pos : V → Euc d} {U : Set (Euc d)} (hU : IsOpen U)
    {X : ℝ≥0 → Ω → Option V} {X' : ℝ≥0 → Ω' → Option V}
    (hX : ∀ t, Measurable (X t)) (hX' : ∀ t, Measurable (X' t))
    (hlaw : P.map (fun ω t => X t ω) = P'.map (fun ω t => X' t ω))
    {Y : Ω → C(ℝ≥0, Euc d)} {Y' : Ω' → C(ℝ≥0, Euc d)}
    (hin : ∀ᵐ ω ∂P, IsRegularTrajectory (fun t => X t ω) ∧
      InterpolatesOn pos (fun t => X t ω) (Y ω))
    (hin' : ∀ᵐ ω ∂P', IsRegularTrajectory (fun t => X' t ω) ∧
      InterpolatesOn pos (fun t => X' t ω) (Y' ω)) :
    P.map (fun ω => (⟨stopAt (Y ω) (interpolatedExitTime pos U (fun t => X t ω))⟩ :
      PathSpace d)) =
    P'.map (fun ω => (⟨stopAt (Y' ω) (interpolatedExitTime pos U (fun t => X' t ω))⟩ :
      PathSpace d)) := by
  have hstop : Measurable fun p : C(ℝ≥0, Euc d) × ℝ≥0∞ => (⟨stopAt p.1 p.2⟩ : PathSpace d) :=
    PathSpace.measurable_mk.comp measurable_stopAt
  have hpair : AEMeasurable (fun ω => (Y ω, interpolatedExitTime pos U (fun t => X t ω))) P :=
    (aemeasurable_of_interpolatesOn P pos X hX Y hin).prodMk
      (aemeasurable_interpolatedExitTime hU hX hin)
  have hpair' : AEMeasurable
      (fun ω => (Y' ω, interpolatedExitTime pos U (fun t => X' t ω))) P' :=
    (aemeasurable_of_interpolatesOn P' pos X' hX' Y' hin').prodMk
      (aemeasurable_interpolatedExitTime hU hX' hin')
  have hjoint : P.map (fun ω => (Y ω, interpolatedExitTime pos U (fun t => X t ω))) =
      P'.map (fun ω => (Y' ω, interpolatedExitTime pos U (fun t => X' t ω))) := by
    refine measure_prod_eq_of_map_eq ?_
    rw [map_version_exitTime_eq hU hX hin, map_version_exitTime_eq hU hX' hin', hlaw]
  have e1 := AEMeasurable.map_map_of_aemeasurable hstop.aemeasurable hpair
  have e2 := AEMeasurable.map_map_of_aemeasurable hstop.aemeasurable hpair'
  rw [hjoint] at e1
  exact e1.symm.trans e2

end Processes

end ParameterizedWalk
