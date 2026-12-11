import PositiveQMetric.S12.WeightedRecovery
import PositiveQMetric.S12.IntrinsicPaths
import PositiveQMetric.S12.RationalReconstruction
import PositiveQMetric.S12.IntrinsicBuffered
import HigherDimLQGMetric.Sec6.Curves

/-!
# SV-12.13: weighted intrinsic reconstruction

Proposition 12.16, paper p. 49, text lines 2603–2611; display (12.7)
is at paper p. 45, text lines 2418–2426. The assertions are deterministic
for every positive continuous weight on the original enhanced event.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped ENNReal NNReal
open HigherDimLQGMetric LQGMetric.MetricGeometry

namespace PositiveQMetric
variable {d : ℕ}

/-- SV-12.13: local intrinsic rational density survives every positive
continuous weight, with bounds taken only in one endpoint neighborhood. -/
theorem weighted_localIntrinsicRationalDensity
    (D : LSCMetric (Space d)) (hD : LengthMetricInput D.toExtMetric)
    (hb : MetricBallsBoundedInput D.toExtMetric)
    (hdensity : LocalIntrinsicRationalDensityInput D.toExtMetric)
    (w : Space d → ℝ) (hw : Continuous w) (hpos : ∀ x, 0 < w x) :
    LocalIntrinsicRationalDensityInput
      (D.toExtMetric.weighted w (hw.comp (sv12_continuous_val D hb)) hpos) := by
  let W := D.toExtMetric.weighted w (hw.comp (sv12_continuous_val D hb)) hpos
  intro U hU x hx hxs η hη
  have hxsD : D.toExtMetric.Nonsingular x :=
    (D.toExtMetric.nonsingular_weighted_iff hD w
      (hw.comp (sv12_continuous_val D hb)) hpos x).mp hxs
  let M := w x + 1
  have hM : 0 < M := by dsimp [M]; linarith [hpos x]
  let V := U ∩ w ⁻¹' Iio M
  have hV : IsOpen V := hU.inter (hw.isOpen_preimage _ isOpen_Iio)
  have hxV : x ∈ V := ⟨hx, by dsimp [M]; simp⟩
  obtain ⟨q, hq, hcost⟩ := hdensity V hV x hxV hxsD (η / M) (div_pos hη hM)
  refine ⟨q, hq.1, ?_⟩
  have hbound : D.toExtMetric.weightedDistOn w V (x, HigherDimLFPP.ratPt q) ≤
      ENNReal.ofReal M * D.toExtMetric.internal V (⟨x, hxV⟩, ⟨_, hq⟩) := by
    rw [← D.toExtMetric.weightedDistOn_const V hM]
    exact D.toExtMetric.weightedDistOn_mono_weight V (fun z hz => hz.2.le) _
  have hmul : ENNReal.ofReal M * ENNReal.ofReal (η / M) = ENNReal.ofReal η := by
    rw [← ENNReal.ofReal_mul hM.le]
    congr 1
    field_simp
  calc W.internal U (⟨x, hx⟩, ⟨_, hq.1⟩)
      ≤ W.internal V (⟨x, hxV⟩, ⟨_, hq⟩) := W.internal_anti (show V ⊆ U from inter_subset_left)
        (⟨x, hxV⟩ : V) (⟨HigherDimLFPP.ratPt q, hq⟩ : V)
    _ = D.toExtMetric.weightedDistOn w V (x, HigherDimLFPP.ratPt q) :=
      D.toExtMetric.internal_weighted w (hw.comp (sv12_continuous_val D hb)) hpos V _ _
    _ ≤ ENNReal.ofReal M * D.toExtMetric.internal V (⟨x, hxV⟩, ⟨_, hq⟩) := hbound
    _ < ENNReal.ofReal M * ENNReal.ofReal (η / M) :=
      by
      simpa only [mul_comm] using ENNReal.mul_lt_mul_left
        (ENNReal.ofReal_pos.mpr hM).ne' ENNReal.ofReal_ne_top hcost
    _ = ENNReal.ofReal η := hmul

end PositiveQMetric

namespace PositiveQMetric

/-- First exit or last entry selects a compactly confined crossing arm,
regardless of the order of the original visiting times. -/
theorem exists_closed_crossing_arm {X : Type*} [TopologicalSpace X]
    {A B : Set X} (hA : IsOpen A) (hBA : B ⊆ A)
    {P : ℝ → X} {a b : ℝ} (hP : ContinuousOn P (Icc a b))
    (hB : ∃ u ∈ Icc a b, P u ∈ B) (hAc : ∃ v ∈ Icc a b, P v ∉ A) :
    ∃ s t : ℝ, a ≤ s ∧ s ≤ t ∧ t ≤ b ∧
      MapsTo P (Icc s t) (closure A) ∧
      (∃ u ∈ Icc s t, P u ∈ B) ∧ (∃ v ∈ Icc s t, P v ∉ A) := by
  obtain ⟨u, hu, hBu⟩ := hB
  obtain ⟨v, hv, hAv⟩ := hAc
  rcases le_total u v with huv | hvu
  · obtain ⟨τ, hτ, hfront, hbefore⟩ := HigherDimLQGMetric.S6a.exists_first_exit hA
      (hP.mono (Icc_subset_Icc hu.1 hv.2)) (hBA hBu)
      (right_mem_Icc.mpr huv) hAv
    refine ⟨u, τ, hu.1, hτ.1, hτ.2.trans hv.2, ?_,
      ⟨u, left_mem_Icc.mpr hτ.1, hBu⟩, ⟨τ, right_mem_Icc.mpr hτ.1, ?_⟩⟩
    · intro q hq
      rcases hq.2.lt_or_eq with hqτ | rfl
      · exact subset_closure (hbefore q ⟨hq.1, hqτ⟩)
      · exact frontier_subset_closure hfront
    · exact (hA.frontier_eq ▸ hfront).2
  · obtain ⟨τ, hτ, hfront, hafter⟩ := HigherDimLQGMetric.S6a.exists_last_entry hA
      (hP.mono (Icc_subset_Icc hv.1 hu.2)) (hBA hBu)
      (left_mem_Icc.mpr hvu) hAv
    refine ⟨τ, u, hv.1.trans hτ.1, hτ.2, hu.2, ?_,
      ⟨u, right_mem_Icc.mpr hτ.2, hBu⟩, ⟨τ, left_mem_Icc.mpr hτ.2, ?_⟩⟩
    · intro q hq
      rcases hq.1.lt_or_eq with hτq | rfl
      · exact subset_closure (hafter q ⟨hτq, hq.2⟩)
      · exact frontier_subset_closure hfront
    · exact (hA.frontier_eq ▸ hfront).2

end PositiveQMetric

namespace PositiveQMetric.ExtMetric
variable {α : Type*}

/-- A local positive weight bound controls unweighted length, including
extended values. No metric-continuity assumption is needed for this estimate. -/
theorem len_le_of_weightedLen_le (D : ExtMetric α) {w : α → ℝ}
    {P : ℝ → α} {a b m T : ℝ} (hab : a ≤ b) (hm : 0 < m)
    (hlo : ∀ t ∈ Icc a b, m ≤ w (P t))
    (hcost : D.weightedLen w P a b ≤ ENNReal.ofReal T) :
    D.len P a b ≤ ENNReal.ofReal (T / m) := by
  rw [ENNReal.ofReal_div_of_pos hm]
  apply (ENNReal.le_div_iff_mul_le
    (Or.inl (ENNReal.ofReal_pos.mpr hm).ne') (Or.inl ENNReal.ofReal_ne_top)).mpr
  rw [mul_comm]
  exact (ofReal_mul_curveLength_le_weightedLength (P := D.pt ∘ P)
    (w := w ∘ D.val) hab hlo).trans hcost

end PositiveQMetric.ExtMetric

namespace PositiveQMetric
variable {d : ℕ}

/-- SV-12.13: bounded-path germ access survives arbitrary positive continuous
weights. First-exit arms keep the lower and upper weight bounds local. -/
theorem weighted_boundedPathGermAccess
    (D : LSCMetric (Space d)) (hD : LengthMetricInput D.toExtMetric)
    (hb : MetricBallsBoundedInput D.toExtMetric)
    (hgerm : BoundedPathGermAccessInput D.toExtMetric)
    (w : Space d → ℝ) (hw : Continuous w) (hpos : ∀ x, 0 < w x) :
    BoundedPathGermAccessInput
      (D.toExtMetric.weighted w (hw.comp (sv12_continuous_val D hb)) hpos) := by
  let E := D.toExtMetric
  have hval := sv12_continuous_val D hb
  let W := E.weighted w (hw.comp hval) hpos
  intro x hxs U Z hU hxU hZ hxZ T η hη
  have hxD : E.Nonsingular x :=
    (E.nonsingular_weighted_iff hD w (hw.comp hval) hpos x).mp hxs
  let K := Metric.closedBall x 1
  have hK : IsCompact K := isCompact_closedBall x 1
  have hxK : x ∈ K := Metric.mem_closedBall_self zero_le_one
  obtain ⟨zmin, hzmin, hmin⟩ := hK.exists_isMinOn ⟨x, hxK⟩ hw.continuousOn
  obtain ⟨zmax, hzmax, hmax⟩ := hK.exists_isMaxOn ⟨x, hxK⟩ hw.continuousOn
  let m := w zmin
  let M := w zmax
  have hm : 0 < m := hpos zmin
  have hM : 0 < M := hpos zmax
  let V := (U ∩ Z) ∩ Metric.ball x 1
  have hV : IsOpen V := (hU.inter hZ).inter Metric.isOpen_ball
  have hxV : x ∈ V := ⟨⟨hxU, hxZ⟩, Metric.mem_ball_self zero_lt_one⟩
  have hVK : V ⊆ K := fun z hz => Metric.ball_subset_closedBall hz.2
  obtain ⟨ρ, r, hρ, hρr, hcl, hg⟩ := hgerm x hxD V V hV hxV hV hxV
    (T / m) (η / M) (div_pos hη hM)
  have hclV : closure (HigherDimLFPP.DGZ.obox x r) ⊆ V := fun z hz => (hcl hz).1
  refine ⟨ρ, r, hρ, hρr, fun z hz => (hclV hz).1, ?_⟩
  intro P a b hP hfin hT hhit hexit
  have hEc : ContinuousOn (E.pt ∘ P) (Icc a b) :=
    (E.continuous_from_weighted w (hw.comp hval) hpos).comp_continuousOn hP.2
  have hPc : ContinuousOn P (Icc a b) := hval.comp_continuousOn hEc
  obtain ⟨s, t, has, hst, htb, hclosed, hhit', hexit'⟩ := exists_closed_crossing_arm
    (HigherDimLFPP.DGZ.isOpen_obox x r)
    (fun z hz i => (hz i).trans hρr) hPc hhit hexit
  have hsub : Icc s t ⊆ Icc a b := Icc_subset_Icc has htb
  have hEt : E.IsCurve P s t := ⟨hst, hEc.mono hsub⟩
  have hT0 : 0 ≤ T := ENNReal.toReal_nonneg.trans hT
  have hWbound : W.len P s t ≤ ENNReal.ofReal T := by
    have hfull : W.len P a b ≤ ENNReal.ofReal T := by
      rw [← ENNReal.ofReal_toReal hfin.ne]
      exact ENNReal.ofReal_le_ofReal hT
    exact (W.len_subinterval_le P has htb).trans hfull
  have hEbound : E.len P s t ≤ ENNReal.ofReal (T / m) := by
    apply E.len_le_of_weightedLen_le hst hm
      (fun u hu => hmin (hVK (hclV (hclosed hu))))
    rw [← E.len_weighted w (hw.comp hval) hpos hEt.2]
    exact hWbound
  have hEfin : E.len P s t < ⊤ := hEbound.trans_lt ENNReal.ofReal_lt_top
  have hET : (E.len P s t).toReal ≤ T / m := by
    have ht := ENNReal.toReal_mono ENNReal.ofReal_ne_top hEbound
    rwa [ENNReal.toReal_ofReal (div_nonneg hT0 hm.le)] at ht
  obtain ⟨u, hu, hPu, hxu⟩ := hg P s t hEt hEfin hET hhit' hexit'
  have hPuV : P u ∈ V := hPu.1
  have hupper : E.weightedDistOn w V (x, P u) ≤
      ENNReal.ofReal M * E.internal V (⟨x, hxV⟩, ⟨P u, hPuV⟩) := by
    rw [← E.weightedDistOn_const V hM]
    exact E.weightedDistOn_mono_weight V (fun z hz => hmax (hVK hz)) _
  have hsmall : E.internal V (⟨x, hxV⟩, ⟨P u, hPuV⟩) < ENNReal.ofReal (η / M) := by
    exact (E.internal_anti (show V ∩ V ⊆ V from inter_subset_left)
      (⟨x, ⟨hxV, hxV⟩⟩ : ↥(V ∩ V)) (⟨P u, hPu⟩ : ↥(V ∩ V))).trans_lt hxu
  refine ⟨u, hsub hu, hPuV.1, ?_⟩
  calc W.internal (U ∩ Z) (⟨x, ⟨hxU, hxZ⟩⟩, ⟨P u, hPuV.1⟩)
      ≤ W.internal V (⟨x, hxV⟩, ⟨P u, hPuV⟩) :=
        W.internal_anti (show V ⊆ U ∩ Z from inter_subset_left) (⟨x, hxV⟩ : V) ⟨P u, hPuV⟩
    _ = E.weightedDistOn w V (x, P u) := E.internal_weighted w (hw.comp hval) hpos V _ _
    _ ≤ ENNReal.ofReal M * E.internal V (⟨x, hxV⟩, ⟨P u, hPuV⟩) := hupper
    _ < ENNReal.ofReal M * ENNReal.ofReal (η / M) := by
      simpa only [mul_comm] using ENNReal.mul_lt_mul_left
        (ENNReal.ofReal_pos.mpr hM).ne' ENNReal.ofReal_ne_top hsmall
    _ = ENNReal.ofReal η := by
      rw [← ENNReal.ofReal_mul hM.le]
      congr 1
      field_simp

end PositiveQMetric

namespace PositiveQMetric
variable {α : Type*} [MetricSpace α]

/-- A first-exit endpoint has controlled unweighted distance from the
starting point, using only the weight minimum in that closed ball. -/
theorem exists_exit_point_of_weightedLen_le
    (D : ExtMetric α) (hval : Continuous D.val) {w : α → ℝ}
    {P : ℝ → α} {a b m T r : ℝ} {x : α}
    (hP : D.IsCurve P a b) (hm : 0 < m)
    (hlo : ∀ z ∈ Metric.closedBall x r, m ≤ w z)
    (hcost : D.weightedLen w P a b ≤ ENNReal.ofReal T)
    (hstart : P a ∈ Metric.ball x r) (hend : P b ∉ Metric.ball x r) :
    ∃ z ∈ Metric.sphere x r, D (P a, z) ≤ ENNReal.ofReal (T / m) := by
  obtain ⟨τ, hτ, hfront, hbefore⟩ := HigherDimLQGMetric.S6a.exists_first_exit
    Metric.isOpen_ball (hval.comp_continuousOn hP.2) hstart
    (right_mem_Icc.mpr hP.1) hend
  have hclosed : MapsTo P (Icc a τ) (Metric.closedBall x r) := by
    intro t ht
    rcases ht.2.lt_or_eq with htt | rfl
    · exact Metric.ball_subset_closedBall (hbefore t ⟨ht.1, htt⟩)
    · exact Metric.sphere_subset_closedBall (Metric.frontier_ball_subset_sphere hfront)
  refine ⟨P τ, Metric.frontier_ball_subset_sphere hfront, (D.le_len P hτ.1).trans ?_⟩
  apply D.len_le_of_weightedLen_le hτ.1 hm (fun t ht => hlo _ (hclosed ht))
  exact (weightedLength_mono_interval (P := D.pt ∘ P) (w := w ∘ D.val)
    le_rfl hτ.1 hτ.2).trans hcost

end PositiveQMetric

namespace PositiveQMetric
variable {d : ℕ}

/-- SV-12.13: off-diagonal limits of uniformly bounded weighted connections
are nonsingular. Compactness is needed only for their first-exit endpoints,
and global lower semicontinuity is used only for the original metric. -/
theorem nonsingular_of_bounded_weighted_connections
    (D : LSCMetric (Space d)) (hD : LengthMetricInput D.toExtMetric)
    (hb : MetricBallsBoundedInput D.toExtMetric)
    (w : Space d → ℝ) (hw : Continuous w) (hpos : ∀ x, 0 < w x)
    {xn yn : ℕ → Space d} {x y : Space d}
    (hx : Tendsto xn atTop (𝓝 x)) (hy : Tendsto yn atTop (𝓝 y)) (hxy : x ≠ y)
    {C : ℝ≥0∞} (hC : C < ⊤)
    (hcost : ∀ n, (D.toExtMetric.weighted w (hw.comp (sv12_continuous_val D hb)) hpos)
      (xn n, yn n) ≤ C) :
    (D.toExtMetric.weighted w (hw.comp (sv12_continuous_val D hb)) hpos).Nonsingular x := by
  let E := D.toExtMetric
  have hval := sv12_continuous_val D hb
  let W := E.weighted w (hw.comp hval) hpos
  let r : ℝ := dist x y / 2
  have hr : 0 < r := half_pos (dist_pos.mpr hxy)
  have hyout : y ∉ Metric.closedBall x r := by
    rw [Metric.mem_closedBall, dist_comm]
    dsimp [r]
    linarith [dist_pos.mpr hxy]
  have hev : ∀ᶠ n in atTop, xn n ∈ Metric.ball x r ∧ yn n ∉ Metric.closedBall x r :=
    (hx.eventually (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr))).and
      (hy.eventually ((isCompact_closedBall x r).isClosed.isOpen_compl.mem_nhds hyout))
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  let K := Metric.closedBall x r
  have hK : IsCompact K := isCompact_closedBall x r
  obtain ⟨zmin, hzmin, hmin⟩ := hK.exists_isMinOn
    ⟨x, Metric.mem_closedBall_self hr.le⟩ hw.continuousOn
  let m := w zmin
  have hm : 0 < m := hpos zmin
  let R : ℝ≥0∞ := C + 1
  have hR : R < ⊤ := ENNReal.add_lt_top.mpr ⟨hC, by simp⟩
  have hcurve (n : ℕ) : ∃ (P : ℝ → Space d) (a b : ℝ),
      E.IsCurve P a b ∧ P a = xn (n + N) ∧ P b = yn (n + N) ∧
      E.weightedLen w P a b ≤ ENNReal.ofReal R.toReal := by
    have hInt : W.internal univ
        (⟨xn (n + N), mem_univ _⟩, ⟨yn (n + N), mem_univ _⟩) < R := by
      rw [W.internal_univ (E.weighted_isLength w (hw.comp hval) hpos)]
      exact (hcost (n + N)).trans_lt (ENNReal.lt_add_right hC.ne one_ne_zero)
    obtain ⟨P, a, b, hP, _, hPa, hPb, hlen⟩ := W.exists_curve_of_internal_lt _ _ hInt
    have hEc : ContinuousOn (E.pt ∘ P) (Icc a b) :=
      (E.continuous_from_weighted w (hw.comp hval) hpos).comp_continuousOn hP.2
    refine ⟨P, a, b, ⟨hP.1, hEc⟩, hPa, hPb, ?_⟩
    rw [← E.len_weighted w (hw.comp hval) hpos hEc, ENNReal.ofReal_toReal hR.ne]
    exact hlen.le
  have hexit (n : ℕ) : ∃ z ∈ Metric.sphere x r,
      E (xn (n + N), z) ≤ ENNReal.ofReal (R.toReal / m) := by
    obtain ⟨P, a, b, hP, hPa, hPb, hlen⟩ := hcurve n
    have hn := hN (n + N) (Nat.le_add_left N n)
    obtain ⟨z, hz, hdz⟩ := exists_exit_point_of_weightedLen_le E hval hP hm
      (fun z hz => hmin hz) hlen (hPa.symm ▸ hn.1)
      (hPb.symm ▸ (fun hz => hn.2 (Metric.ball_subset_closedBall hz)))
    exact ⟨z, hz, hPa ▸ hdz⟩
  choose zn hzn hdist using hexit
  obtain ⟨z, hz, φ, hφ, hlimz⟩ := (isCompact_sphere x r).tendsto_subseq hzn
  have hlimx : Tendsto (fun n => xn (φ n + N)) atTop (𝓝 x) :=
    hx.comp ((tendsto_add_atTop_nat N).comp hφ.tendsto_atTop)
  have hDdist : E (x, z) ≤ ENNReal.ofReal (R.toReal / m) := by
    exact (D.lowerSemicontinuous.isClosed_preimage _).mem_of_tendsto
      (hlimx.prodMk_nhds hlimz) (Eventually.of_forall fun n => hdist (φ n))
  have hzx : z ≠ x := by
    intro heq
    have hzr := Metric.mem_sphere.mp hz
    rw [heq, dist_self] at hzr
    exact hr.ne' hzr.symm
  exact (E.nonsingular_weighted_iff hD w (hw.comp hval) hpos x).mpr
    ⟨z, hzx, hDdist.trans_lt ENNReal.ofReal_lt_top⟩

end PositiveQMetric

namespace PositiveQMetric
variable {d : ℕ}

/-- SV-12.13: actual weighted intrinsic distances are relatively Euclidean
lower semicontinuous in every open domain, without global weight bounds. -/
theorem lowerSemicontinuous_weighted_intrinsic
    (D : LSCMetric (Space d)) (hD : LengthMetricInput D.toExtMetric)
    (hb : MetricBallsBoundedInput D.toExtMetric)
    (hgerm : BoundedPathGermAccessInput D.toExtMetric)
    (w : Space d → ℝ) (hw : Continuous w) (hpos : ∀ x, 0 < w x)
    {U : Set (Space d)} (hU : IsOpen U) :
    LowerSemicontinuous ((D.toExtMetric.weighted w
      (hw.comp (sv12_continuous_val D hb)) hpos).internal U) := by
  let E := D.toExtMetric
  have hval := sv12_continuous_val D hb
  let W := E.weighted w (hw.comp hval) hpos
  have hWval : Continuous W.val := hval.comp (E.continuous_from_weighted w (hw.comp hval) hpos)
  apply lowerSemicontinuous_intrinsic_of_endpoint_limits W hWval
    (weighted_boundedPathGermAccess D hD hb hgerm w hw hpos) hU
  intro z zlim C hC hz hconv hxy
  have hx : Tendsto (fun n => ((z n).1 : Space d)) atTop (𝓝 (zlim.1 : Space d)) :=
    ((continuous_subtype_val.comp continuous_fst).tendsto zlim).comp hconv
  have hy : Tendsto (fun n => ((z n).2 : Space d)) atTop (𝓝 (zlim.2 : Space d)) :=
    ((continuous_subtype_val.comp continuous_snd).tendsto zlim).comp hconv
  have hcost (n : ℕ) : W ((z n).1, (z n).2) ≤ C := (W.le_internal U (z n)).trans (hz n)
  exact ⟨nonsingular_of_bounded_weighted_connections D hD hb w hw hpos hx hy hxy hC hcost,
    nonsingular_of_bounded_weighted_connections D hD hb w hw hpos hy hx hxy.symm hC
      (fun n => by rw [W.comm]; exact hcost n)⟩

/-- SV-12.13, weighted (12.6): the actual weighted intrinsic metric equals
its relative rational lower envelope for every positive continuous weight. -/
theorem weighted_intrinsic_eq_rationalEnvelope
    (D : LSCMetric (Space d)) (hD : LengthMetricInput D.toExtMetric)
    (hb : MetricBallsBoundedInput D.toExtMetric)
    (hgerm : BoundedPathGermAccessInput D.toExtMetric)
    (hdensity : LocalIntrinsicRationalDensityInput D.toExtMetric)
    (w : Space d → ℝ) (hw : Continuous w) (hpos : ∀ x, 0 < w x)
    {U : Set (Space d)} (hU : IsOpen U) (z : U × U) :
    (D.toExtMetric.weighted w (hw.comp (sv12_continuous_val D hb)) hpos).internal U z =
      rationalEnvelope U ((D.toExtMetric.weighted w
        (hw.comp (sv12_continuous_val D hb)) hpos).internal U) z :=
  intrinsic_eq_rationalEnvelope_of_lowerSemicontinuous _
    (weighted_localIntrinsicRationalDensity D hD hb hdensity w hw hpos) hU
    (lowerSemicontinuous_weighted_intrinsic D hD hb hgerm w hw hpos hU) z

/-- The raw epigraph input is preserved by every deterministic subsequence.
This is the small carrier adapter of Appendix A.4's
`EpigraphFun.EpiConverges.comp_strictMono`, retaining its exact filling argument. -/
theorem epigraphConvergenceInput_comp_strictMono
    {Dn : ℕ → ExtMetric (Space d)} {D : ExtMetric (Space d)}
    (hepi : EpigraphConvergenceInput Dn D) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    EpigraphConvergenceInput (Dn ∘ φ) D := by
  classical
  refine ⟨fun p q hp => ?_, fun q => ?_⟩
  · let p' : ℕ → Space d × Space d := fun n =>
      if h : ∃ k, φ k = n then p (Nat.find h) else q
    have hp'φ : ∀ k, p' (φ k) = p k := by
      intro k
      have h : ∃ j, φ j = φ k := ⟨k, rfl⟩
      simp only [p', dite_eq_left h]
      exact congrArg p (hφ.injective (Nat.find_spec h))
    have hp' : Tendsto p' atTop (𝓝 q) := by
      refine tendsto_nhds.2 fun s hs hqs => ?_
      obtain ⟨K, hK⟩ := eventually_atTop.1 (hp (hs.mem_nhds hqs))
      refine eventually_atTop.2 ⟨φ K, fun n hn => ?_⟩
      by_cases h : ∃ k, φ k = n
      · have hk : φ (Nat.find h) = n := Nat.find_spec h
        have hK' : K ≤ Nat.find h := hφ.le_iff_le.1 (hn.trans_eq hk.symm)
        simpa only [p', Set.mem_preimage, dite_eq_left h] using hK _ hK'
      · simpa only [p', Set.mem_preimage, dite_eq_right h] using hqs
    calc (D q : EReal) ≤ liminf (fun n => (Dn n (p' n) : EReal)) atTop := hepi.1 p' q hp'
      _ ≤ liminf (fun n => (Dn n (p' n) : EReal)) (map φ atTop) :=
        liminf_le_liminf_of_le hφ.tendsto_atTop
      _ = liminf (fun k => ((Dn ∘ φ) k (p k) : EReal)) atTop := by
        rw [← liminf_comp]
        simp only [Function.comp_def, hp'φ]
  · obtain ⟨p, hp, hFp⟩ := hepi.2 q
    exact ⟨p ∘ φ, hp.comp hφ.tendsto_atTop, hFp.comp hφ.tendsto_atTop⟩

/-- The exact finite-path recovery predecessor for the weighted metrics is a
conclusion of SV-12.12, including fixed rational endpoints and confinement. -/
theorem weighted_finitePathRecovery
    (D : LSCMetric (Space d)) (Dn : ℕ → ExtMetric (Space d))
    (hb : MetricBallsBoundedInput D.toExtMetric)
    (hvaln : ∀ n, Continuous (Dn n).val)
    (hDn : ∀ n, LengthMetricInput (Dn n))
    (hepi : EpigraphConvergenceInput Dn D.toExtMetric)
    (hrec : FinitePathRecoveryInput Dn D.toExtMetric)
    (w : Space d → ℝ) (wn : ℕ → Space d → ℝ)
    (hw : Continuous w) (hwn : ∀ n, Continuous (wn n))
    (hpos : ∀ x, 0 < w x) (hposn : ∀ n x, 0 < wn n x)
    (hlimw : ∀ K : Set (Space d), IsCompact K → TendstoUniformlyOn wn w atTop K) :
    FinitePathRecoveryInput
      (fun n => (Dn n).weighted (wn n) ((hwn n).comp (hvaln n)) (hposn n))
      (D.toExtMetric.weighted w (hw.comp (sv12_continuous_val D hb)) hpos) := by
  intro P a b hP hfin O hO hPO
  obtain ⟨hc, hDfin, _⟩ := D.toExtMetric.weighted_metricLength_eq w
    (hw.comp (sv12_continuous_val D hb)) hpos hP.1 hP.2 hfin
  obtain ⟨Qn, hQn, hlimQ, hlenQ, hstart, hend⟩ := exists_weighted_recovery D Dn hb
    hvaln hepi hrec hw hwn hpos hposn hlimw ⟨hP.1, hc⟩ hDfin hO hPO
  refine ⟨Qn, fun n => ⟨⟨(hQn n).1.1, ?_⟩, (hQn n).2⟩,
    hlimQ, hlenQ, hstart, hend⟩
  exact ((Dn n).continuous_to_weighted (hDn n) (wn n)
    ((hwn n).comp (hvaln n)) (hposn n)).comp_continuousOn (hQn n).1.2

end PositiveQMetric

namespace PositiveQMetric.ExtMetric
variable {α : Type*}

/-- A weighted-Lipschitz path confined where `w≥m` is Lipschitz for the
original metric. The estimate uses subpath lengths, so no global lower bound
for the weighted endpoint distance is assumed. -/
theorem lipschitzOnWith_of_weighted (D : ExtMetric α) (w : α → ℝ)
    (hw : Continuous (w ∘ D.val)) (hpos : ∀ x, 0 < w x)
    {P : ℝ → α} {a b m : ℝ} {L : ℝ≥0}
    (hP : D.IsCurve P a b) (hm : 0 < m)
    (hlo : ∀ t ∈ Icc a b, m ≤ w (P t))
    (hlip : LipschitzOnWith L ((D.weighted w hw hpos).pt ∘ P) (Icc a b)) :
    LipschitzOnWith (Real.toNNReal ((L : ℝ) / m)) (D.pt ∘ P) (Icc a b) := by
  let W := D.weighted w hw hpos
  have key : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t →
      edist (D.pt (P s)) (D.pt (P t)) ≤
        (Real.toNNReal ((L : ℝ) / m) : ℝ≥0∞) * edist s t := by
    intro s hs t ht hst
    have hsub : Icc s t ⊆ Icc a b := Icc_subset_Icc hs.1 ht.2
    have hWlen : W.len P s t ≤ ENNReal.ofReal ((L : ℝ) * (t - s)) := by
      have hv := (hlip.mono hsub).comp_eVariationOn_le (mapsTo_id (Icc s t))
      change eVariationOn ((W.pt ∘ P) ∘ id) (Icc s t) ≤ _ at hv
      simpa only [ExtMetric.len, curveLength, eVariationOn_id_Icc, Function.comp_id,
        ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul L.coe_nonneg] using hv
    have hDlen : D.len P s t ≤ ENNReal.ofReal (((L : ℝ) * (t - s)) / m) := by
      apply D.len_le_of_weightedLen_le hst hm (fun u hu => hlo u (hsub hu))
      rw [← D.len_weighted w hw hpos (hP.2.mono hsub)]
      exact hWlen
    calc edist (D.pt (P s)) (D.pt (P t)) ≤ D.len P s t := D.le_len P hst
      _ ≤ ENNReal.ofReal (((L : ℝ) * (t - s)) / m) := hDlen
      _ = ENNReal.ofReal ((L : ℝ) / m) * ENNReal.ofReal (t - s) := by
        rw [← ENNReal.ofReal_mul (div_nonneg L.coe_nonneg hm.le)]
        congr 1
        ring
      _ = (Real.toNNReal ((L : ℝ) / m) : ℝ≥0∞) * edist s t := by
        rw [edist_dist, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hst), neg_sub]
        rfl
  intro s hs t ht
  change edist (D.pt (P s)) (D.pt (P t)) ≤
    (Real.toNNReal ((L : ℝ) / m) : ℝ≥0∞) * edist s t
  rcases le_total s t with hst | hts
  · exact key s hs t ht hst
  · rw [edist_comm (D.pt (P s)), edist_comm s t]
    exact key t ht s hs hts

end PositiveQMetric.ExtMetric

namespace PositiveQMetric
variable {d : ℕ}

/-- SV-12.13: compact constant-speed extraction is stable under locally
uniform positive continuous weights. A positive bound is used only on the
particular common compact, after discarding finitely many indices. -/
theorem weighted_compactPathExtraction
    (D : LSCMetric (Space d)) (Dn : ℕ → ExtMetric (Space d))
    (hD : LengthMetricInput D.toExtMetric) (hb : MetricBallsBoundedInput D.toExtMetric)
    (hvaln : ∀ n, Continuous (Dn n).val)
    (hepi : EpigraphConvergenceInput Dn D.toExtMetric)
    (hextract : CompactPathExtractionInput Dn D.toExtMetric)
    (w : Space d → ℝ) (wn : ℕ → Space d → ℝ)
    (hw : Continuous w) (hwn : ∀ n, Continuous (wn n))
    (hpos : ∀ x, 0 < w x) (hposn : ∀ n x, 0 < wn n x)
    (hlimw : ∀ K : Set (Space d), IsCompact K → TendstoUniformlyOn wn w atTop K) :
    CompactPathExtractionInput
      (fun n => (Dn n).weighted (wn n) ((hwn n).comp (hvaln n)) (hposn n))
      (D.toExtMetric.weighted w (hw.comp (sv12_continuous_val D hb)) hpos) := by
  intro φ hφ K hK L Pn hPn hPnK hlip
  let E := D.toExtMetric
  have hval := sv12_continuous_val D hb
  let W := E.weighted w (hw.comp hval) hpos
  let Wn := fun n => (Dn n).weighted (wn n) ((hwn n).comp (hvaln n)) (hposn n)
  have hPc (n : ℕ) : (Dn (φ n)).IsCurve (Pn n) 0 1 :=
    ⟨zero_le_one, ((Dn (φ n)).continuous_from_weighted (wn (φ n))
      ((hwn (φ n)).comp (hvaln (φ n))) (hposn (φ n))).comp_continuousOn (hPn n).2⟩
  obtain ⟨zmin, hzmin, hmin⟩ := hK.exists_isMinOn
    ⟨Pn 0 0, hPnK 0 (by simp)⟩ hw.continuousOn
  let m := w zmin / 2
  have hm : 0 < m := half_pos (hpos zmin)
  have hevent : ∀ᶠ n in atTop, ∀ x ∈ K, m ≤ wn n x := by
    have hu := Metric.tendstoUniformlyOn_iff.mp (hlimw K hK) m hm
    filter_upwards [hu] with n hn x hx
    have hd := hn x hx
    rw [Real.dist_eq, abs_lt] at hd
    have hminx : w zmin ≤ w x := hmin hx
    dsimp [m] at hd ⊢
    linarith
  obtain ⟨N, hN⟩ := eventually_atTop.mp hevent
  let χ : ℕ → ℕ := fun n => φ (n + N)
  have hχ : StrictMono χ := fun i j hij => hφ (Nat.add_lt_add_right hij N)
  have hbaseLip (n : ℕ) : LipschitzOnWith (Real.toNNReal ((L : ℝ) / m))
      ((Dn (χ n)).pt ∘ Pn (n + N)) (Icc (0 : ℝ) 1) :=
    (Dn (χ n)).lipschitzOnWith_of_weighted (wn (χ n))
      ((hwn (χ n)).comp (hvaln (χ n))) (hposn (χ n)) (hPc (n + N)) hm
      (fun t ht => hN (χ n) ((Nat.le_add_left N n).trans (hφ.id_le (n + N)))
        _ (hPnK (n + N) ht)) (hlip (n + N))
  obtain ⟨ψ, hψ, P, hP, hPK, hlimP, _⟩ := hextract χ hχ K hK
    (Real.toNNReal ((L : ℝ) / m)) (fun n => Pn (n + N))
    (fun n => hPc (n + N)) (fun n => hPnK (n + N)) hbaseLip
  let θ : ℕ → ℕ := fun n => ψ n + N
  have hθ : StrictMono θ := fun i j hij => Nat.add_lt_add_right (hψ hij) N
  have hindex : StrictMono (φ ∘ θ) := hφ.comp hθ
  have hepi' := epigraphConvergenceInput_comp_strictMono hepi hindex
  have hlimw' : TendstoUniformlyOn (fun n => wn (φ (θ n))) w atTop K := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    exact hindex.tendsto_atTop.eventually
      (Metric.tendstoUniformlyOn_iff.mp (hlimw K hK) ε hε)
  have hlow := weightedLen_le_liminf_of_uniformly E (Dn ∘ (φ ∘ θ)) hK hepi'
    (hval.comp_continuousOn hP.2)
    (fun n => (hvaln (φ (θ n))).comp_continuousOn (hPc (θ n)).2)
    hPK (fun n => hPnK (θ n)) hlimP hw.continuousOn
    (fun n => (hwn (φ (θ n))).continuousOn) hlimw'
  refine ⟨θ, hθ, P, ⟨zero_le_one,
    (E.continuous_to_weighted hD w (hw.comp hval) hpos).comp_continuousOn hP.2⟩,
    hPK, hlimP, ?_⟩
  rw [E.len_weighted w (hw.comp hval) hpos hP.2]
  simp_rw [(Dn (φ (θ _))).len_weighted (wn (φ (θ _)))
    ((hwn (φ (θ _))).comp (hvaln (φ (θ _)))) (hposn (φ (θ _))) (hPc (θ _)).2]
  exact hlow

end PositiveQMetric

namespace PositiveQMetric
variable {d : ℕ}

/-- SV-12.13, weighted (12.7): both outer-buffer formulas for every locally
uniformly convergent family of positive continuous weights. The infimum is
over the same countable compactly contained rational polycubes. -/
theorem weighted_intrinsic_eq_buffered_limits
    (D : LSCMetric (Space d)) (Dn : ℕ → ExtMetric (Space d))
    (hD : LengthMetricInput D.toExtMetric) (hb : MetricBallsBoundedInput D.toExtMetric)
    (hvaln : ∀ n, Continuous (Dn n).val) (hDn : ∀ n, LengthMetricInput (Dn n))
    (hepi : EpigraphConvergenceInput Dn D.toExtMetric)
    (hextract : CompactPathExtractionInput Dn D.toExtMetric)
    (hrec : FinitePathRecoveryInput Dn D.toExtMetric)
    (w : Space d → ℝ) (wn : ℕ → Space d → ℝ)
    (hw : Continuous w) (hwn : ∀ n, Continuous (wn n))
    (hpos : ∀ x, 0 < w x) (hposn : ∀ n x, 0 < wn n x)
    (hlimw : ∀ K : Set (Space d), IsCompact K → TendstoUniformlyOn wn w atTop K)
    {U : Set (Space d)} (hU : IsOpen U) (p q : Fin d → ℚ)
    (hp : HigherDimLFPP.ratPt p ∈ U) (hq : HigherDimLFPP.ratPt q ∈ U) :
    let W := D.toExtMetric.weighted w (hw.comp (sv12_continuous_val D hb)) hpos
    let Wn := fun n => (Dn n).weighted (wn n) ((hwn n).comp (hvaln n)) (hposn n)
    W.internal U (⟨HigherDimLFPP.ratPt p, hp⟩, ⟨HigherDimLFPP.ratPt q, hq⟩) =
      (⨅ V : BufferPolycube U (HigherDimLFPP.ratPt p) (HigherDimLFPP.ratPt q),
        liminf (bufferedIntrinsicCoordinate Wn U _ _ V) atTop) ∧
    W.internal U (⟨HigherDimLFPP.ratPt p, hp⟩, ⟨HigherDimLFPP.ratPt q, hq⟩) =
      (⨅ V : BufferPolycube U (HigherDimLFPP.ratPt p) (HigherDimLFPP.ratPt q),
        limsup (bufferedIntrinsicCoordinate Wn U _ _ V) atTop) := by
  dsimp only
  apply intrinsic_eq_buffered_limits_of_recovery
  · exact (sv12_continuous_val D hb).comp
      (D.toExtMetric.continuous_from_weighted w (hw.comp (sv12_continuous_val D hb)) hpos)
  · exact weighted_compactPathExtraction D Dn hD hb hvaln hepi hextract w wn hw hwn
      hpos hposn hlimw
  · exact weighted_finitePathRecovery D Dn hb hvaln hDn hepi hrec w wn hw hwn
      hpos hposn hlimw
  · exact hU

end PositiveQMetric
