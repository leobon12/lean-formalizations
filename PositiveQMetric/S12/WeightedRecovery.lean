import PositiveQMetric.S12.WeightedCalculus
import PositiveQMetric.S12.FiniteVariation
import PositiveQMetric.Appendix.A9Weighted
import HigherDimLQGMetric.Sec8.Occupation
import PositiveQMetric.S12.RationalPolycube

/-!
# SV-12.12: compact weighted path limits and recovery

Proposition 12.16, paper pp. 48–49, text lines 2576–2604.
The compact lower bound is the proved varying-weight Stieltjes-sum theorem
of Appendix A.9. For recovery, complementary continuous weights turn
convergence of total unweighted length into weighted length convergence.
All curves and lengths use the shared extended-metric vocabulary.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal
open HigherDimLQGMetric LQGMetric.MetricGeometry

namespace PositiveQMetric.ExtMetric
variable {α : Type*}

/-- The shared weighted length is the existing coordinate Stieltjes formula. -/
theorem weightedLen_eq_weightedLengthWith (D : ExtMetric α) (w : α → ℝ)
    (P : ℝ → α) (a b : ℝ) :
    D.weightedLen w P a b = weightedLengthWith (fun x y => D (x, y)) w P a b := by
  rw [weightedLen, ← weightedLengthWith_edist]
  rfl

/-- The shared metric length is the existing coordinate partition supremum. -/
theorem len_eq_curveLengthWith (D : ExtMetric α) (P : ℝ → α) (a b : ℝ) :
    D.len P a b = curveLengthWith (fun x y => D (x, y)) P a b := by
  rw [len, ← curveLengthWith_edist]
  rfl

end PositiveQMetric.ExtMetric

namespace PositiveQMetric
variable {α : Type*} [MetricSpace α]

/-- SV-12.12: the weighted lower bound on a common Euclidean compact.
It includes infinite lengths and needs only the lower epigraph clause. -/
theorem weightedLen_le_liminf_of_uniformly
    (D : ExtMetric α) (Dn : ℕ → ExtMetric α)
    {w : α → ℝ} {wn : ℕ → α → ℝ} {P : ℝ → α} {Pn : ℕ → ℝ → α}
    {K : Set α} (hK : IsCompact K) {a b : ℝ}
    (hepi : SupercriticalLQGUniqueness.LSCTendsto
      (fun n xy => ((Dn n) xy : EReal)) (fun xy => (D xy : EReal)))
    (hP : ContinuousOn P (Icc a b)) (hPn : ∀ n, ContinuousOn (Pn n) (Icc a b))
    (hPK : MapsTo P (Icc a b) K) (hPnK : ∀ n, MapsTo (Pn n) (Icc a b) K)
    (hlimP : TendstoUniformlyOn Pn P atTop (Icc a b))
    (hw : ContinuousOn w K) (hwn : ∀ n, ContinuousOn (wn n) K)
    (hlimw : TendstoUniformlyOn wn w atTop K) :
    D.weightedLen w P a b ≤ liminf (fun n => (Dn n).weightedLen (wn n) (Pn n) a b) atTop := by
  simp_rw [ExtMetric.weightedLen_eq_weightedLengthWith]
  exact Appendix.weightedLength_le_liminf_of_epigraph hK hepi hP hPn hPK hPnK
    hlimP hw hwn hlimw

end PositiveQMetric

namespace PositiveQMetric
 theorem tendsto_of_le_liminf_of_sum_tendsto {an bn : ℕ → ℝ≥0∞} {a b : ℝ≥0∞}
    (ha : a ≤ liminf an atTop) (hb : b ≤ liminf bn atTop)
    (hfin : b ≠ ⊤)
    (hsum : Tendsto (fun n => an n + bn n) atTop (𝓝 (a + b))) :
    Tendsto an atTop (𝓝 a) := by
  apply Filter.tendsto_of_subseq_tendsto
  intro ns hns
  obtain ⟨z, _, φ, hφ, hz⟩ := (isCompact_univ (X := ℝ≥0∞ × ℝ≥0∞)).tendsto_subseq
    (x := fun n => (an (ns n), bn (ns n))) (fun n => mem_univ _)
  have hidx := hns.comp hφ.tendsto_atTop
  have ha' : a ≤ z.1 := by
    calc a ≤ liminf (fun n => an (ns (φ n))) atTop := ha.trans hidx.liminf_le_liminf_comp
         _ = z.1 := hz.fst_nhds.liminf_eq
  have hb' : b ≤ z.2 := by
    calc b ≤ liminf (fun n => bn (ns (φ n))) atTop := hb.trans hidx.liminf_le_liminf_comp
         _ = z.2 := hz.snd_nhds.liminf_eq
  have heq : z.1 + z.2 = a + b :=
    tendsto_nhds_unique (hz.fst_nhds.add hz.snd_nhds) (hsum.comp hidx)
  have hza : z.1 ≤ a := by
    apply (ENNReal.add_le_add_iff_right hfin).mp
    exact (add_le_add le_rfl hb').trans_eq heq
  exact ⟨φ, (ha'.antisymm hza) ▸ hz.fst_nhds⟩

end PositiveQMetric

namespace PositiveQMetric.ExtMetric
variable {α : Type*}

/-- A constant continuous weight multiplies the actual metric length. -/
theorem weightedLen_const (D : ExtMetric α) (c : ℝ) {P : ℝ → α} {a b : ℝ}
    (hab : a ≤ b) : D.weightedLen (fun _ => c) P a b = ENNReal.ofReal c * D.len P a b := by
  exact le_antisymm (weightedLength_le_ofReal_mul_curveLength fun _ _ => le_rfl)
    (ofReal_mul_curveLength_le_weightedLength hab fun _ _ => le_rfl)

/-- Complementary weights sum to a constant on a finite curve. The upper
bound is needed only along the curve, not on the whole metric space. -/
theorem weightedLen_add_complement (D : ExtMetric α) (w : α → ℝ)
    (hw : Continuous (w ∘ D.val)) (hpos : ∀ x, 0 ≤ w x)
    {P : ℝ → α} {a b C : ℝ} (hP : D.IsCurve P a b) (hfin : D.len P a b ≠ ⊤)
    (hbound : ∀ t ∈ Icc a b, w (P t) ≤ C) :
    D.weightedLen w P a b + D.weightedLen (fun x => C - w x) P a b =
      ENNReal.ofReal C * D.len P a b := by
  let v : D.Space → ℝ := fun x => max (C - w (D.val x)) 0
  have hv : Continuous v := (continuous_const.sub hw).max continuous_const
  have hadd := sec8_weightedLength_add_weight (D.pt ∘ P) hP.1 hP.2 hfin
    (w ∘ D.val) v hw hv (fun x => hpos _) (fun x => le_max_right _ _)
  have hvcongr : weightedLength v (D.pt ∘ P) a b =
      D.weightedLen (fun x => C - w x) P a b := by
    apply weightedLength_congr_weight
    intro t ht
    exact max_eq_left (sub_nonneg.mpr (hbound t ht))
  have hscongr : weightedLength (fun x => (w ∘ D.val) x + v x) (D.pt ∘ P) a b =
      D.weightedLen (fun _ => C) P a b := by
    apply weightedLength_congr_weight
    intro t ht
    dsimp [v]
    rw [max_eq_left (sub_nonneg.mpr (hbound t ht))]
    ring
  rw [hvcongr, hscongr, D.weightedLen_const C hP.1] at hadd
  exact hadd.symm

end PositiveQMetric.ExtMetric

namespace PositiveQMetric
variable {α : Type*} [MetricSpace α]

/-- SV-12.12, the recovery simplification: uniform unweighted path recovery
with convergent finite total lengths automatically recovers every continuous
positive weight, even when the weights vary uniformly on the common compact.
The proof uses complementary lower Stieltjes sums and preserves the paths. -/
theorem weightedLen_tendsto_of_recovery
    (D : ExtMetric α) (Dn : ℕ → ExtMetric α)
    (hval : Continuous D.val) (hvaln : ∀ n, Continuous (Dn n).val)
    {w : α → ℝ} {wn : ℕ → α → ℝ} (hw : Continuous w) (hwn : ∀ n, Continuous (wn n))
    (hpos : ∀ x, 0 < w x) (hposn : ∀ n x, 0 < wn n x)
    {P : ℝ → α} {Pn : ℕ → ℝ → α} {a b : ℝ}
    (hP : D.IsCurve P a b) (hPn : ∀ n, (Dn n).IsCurve (Pn n) a b)
    (hfin : D.len P a b < ⊤) {K : Set α} (hK : IsCompact K)
    (hPK : MapsTo P (Icc a b) K) (hPnK : ∀ n, MapsTo (Pn n) (Icc a b) K)
    (hepi : SupercriticalLQGUniqueness.LSCTendsto
      (fun n xy => ((Dn n) xy : EReal)) (fun xy => (D xy : EReal)))
    (hlimP : TendstoUniformlyOn Pn P atTop (Icc a b))
    (hlimw : TendstoUniformlyOn wn w atTop K)
    (hlimlen : Tendsto (fun n => (Dn n).len (Pn n) a b) atTop (𝓝 (D.len P a b))) :
    Tendsto (fun n => (Dn n).weightedLen (wn n) (Pn n) a b) atTop
      (𝓝 (D.weightedLen w P a b)) := by
  have hPc : ContinuousOn P (Icc a b) := hval.comp_continuousOn hP.2
  have hPnc (n : ℕ) : ContinuousOn (Pn n) (Icc a b) :=
    (hvaln n).comp_continuousOn (hPn n).2
  obtain ⟨B, hB⟩ := (hK.image hw).bddAbove
  let C : ℝ := max B 0 + 1
  have hbound : ∀ x ∈ K, w x ≤ C := by
    intro x hx
    exact (hB (mem_image_of_mem w hx)).trans (by dsimp [C]; linarith [le_max_left B 0])
  have hboundn : ∀ᶠ n in atTop, ∀ x ∈ K, wn n x ≤ C := by
    have hu := Metric.tendstoUniformlyOn_iff.mp hlimw 1 zero_lt_one
    filter_upwards [hu] with n hn x hx
    have hd := hn x hx
    rw [Real.dist_eq, abs_lt] at hd
    have hb := hB (mem_image_of_mem w hx)
    dsimp [C]
    linarith [le_max_left B 0]
  let v : α → ℝ := fun x => C - w x
  let vn : ℕ → α → ℝ := fun n x => C - wn n x
  have hv : Continuous v := continuous_const.sub hw
  have hvn (n : ℕ) : Continuous (vn n) := continuous_const.sub (hwn n)
  have hlimv : TendstoUniformlyOn vn v atTop K := by
    rw [Metric.tendstoUniformlyOn_iff] at hlimw ⊢
    intro ε hε
    filter_upwards [hlimw ε hε] with n hn x hx
    have he : (C - w x) - (C - wn n x) = -(w x - wn n x) := by ring
    simpa only [v, vn, Real.dist_eq, he, abs_neg] using hn x hx
  have hlow := weightedLen_le_liminf_of_uniformly D Dn hK hepi hPc hPnc hPK hPnK
    hlimP hw.continuousOn (fun n => (hwn n).continuousOn) hlimw
  have hlowv := weightedLen_le_liminf_of_uniformly D Dn hK hepi hPc hPnc hPK hPnK
    hlimP hv.continuousOn (fun n => (hvn n).continuousOn) hlimv
  have hvfin : D.weightedLen v P a b ≠ ⊤ := by
    apply ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin.ne)
      (weightedLength_le_ofReal_mul_curveLength (M := C) ?_)
    intro t ht
    dsimp [v]
    linarith [hpos (P t)]
  have hsum : D.weightedLen w P a b + D.weightedLen v P a b =
      ENNReal.ofReal C * D.len P a b :=
    D.weightedLen_add_complement w (hw.comp hval) (fun x => (hpos x).le) hP hfin.ne
      (fun t ht => hbound _ (hPK ht))
  have hsumlim : Tendsto (fun n => (Dn n).weightedLen (wn n) (Pn n) a b +
      (Dn n).weightedLen (vn n) (Pn n) a b) atTop
      (𝓝 (D.weightedLen w P a b + D.weightedLen v P a b)) := by
    rw [hsum]
    apply (ENNReal.continuous_const_mul ENNReal.ofReal_ne_top).continuousAt.tendsto.comp
      hlimlen |>.congr'
    have hf : ∀ᶠ n in atTop, (Dn n).len (Pn n) a b ≠ ⊤ :=
      hlimlen.eventually (isOpen_ne.mem_nhds hfin.ne)
    filter_upwards [hboundn, hf] with n hn hnf
    exact ((Dn n).weightedLen_add_complement (wn n) ((hwn n).comp (hvaln n))
      (fun x => (hposn n x).le) (hPn n) hnf (fun t ht => hn _ (hPnK n ht))).symm
  exact tendsto_of_le_liminf_of_sum_tendsto hlow hlowv hvfin hsumlim

end PositiveQMetric

namespace PositiveQMetric
variable {d : ℕ}

/-- SV-12.12: a compact uniform path limit with finite weighted lower cost
is admissible for the original metric, and its actual weighted metric length
satisfies the lower bound. The conclusion includes constant singular paths. -/
theorem weighted_length_le_liminf_of_uniformly
    (D : LSCMetric (Space d)) (Dn : ℕ → ExtMetric (Space d))
    (hc : FiniteComponentCompleteInput D.toExtMetric)
    (hb : MetricBallsBoundedInput D.toExtMetric)
    (hvaln : ∀ n, Continuous (Dn n).val)
    (hepi : EpigraphConvergenceInput Dn D.toExtMetric)
    {w : Space d → ℝ} {wn : ℕ → Space d → ℝ}
    (hw : Continuous w) (hwn : ∀ n, Continuous (wn n))
    (hpos : ∀ x, 0 < w x) (hposn : ∀ n x, 0 < wn n x)
    {P : ℝ → Space d} {Pn : ℕ → ℝ → Space d} {a b : ℝ}
    (hab : a ≤ b) (hPn : ∀ n, (Dn n).IsCurve (Pn n) a b)
    {K : Set (Space d)} (hK : IsCompact K)
    (hPnK : ∀ n, MapsTo (Pn n) (Icc a b) K)
    (hlimP : TendstoUniformlyOn Pn P atTop (Icc a b))
    (hlimw : TendstoUniformlyOn wn w atTop K)
    (hfinite : liminf (fun n => ((Dn n).weighted (wn n)
      ((hwn n).comp (hvaln n)) (hposn n)).len (Pn n) a b) atTop < ⊤) :
    D.toExtMetric.IsCurve P a b ∧
      (D.toExtMetric.weighted w (hw.comp (sv12_continuous_val D hb)) hpos).len P a b ≤
        liminf (fun n => ((Dn n).weighted (wn n)
          ((hwn n).comp (hvaln n)) (hposn n)).len (Pn n) a b) atTop := by
  have hPnc (n : ℕ) : ContinuousOn (Pn n) (Icc a b) :=
    (hvaln n).comp_continuousOn (hPn n).2
  have hPc : ContinuousOn P (Icc a b) :=
    hlimP.continuousOn (Eventually.of_forall hPnc).frequently
  have hPK : MapsTo P (Icc a b) K := by
    intro t ht
    exact hK.isClosed.mem_of_tendsto (hlimP.tendsto_at ht)
      (Eventually.of_forall fun n => hPnK n ht)
  have hlen (n : ℕ) : ((Dn n).weighted (wn n)
      ((hwn n).comp (hvaln n)) (hposn n)).len (Pn n) a b =
        (Dn n).weightedLen (wn n) (Pn n) a b :=
    (Dn n).len_weighted (wn n) ((hwn n).comp (hvaln n)) (hposn n) (hPn n).2
  simp_rw [hlen] at hfinite ⊢
  have hlow := weightedLen_le_liminf_of_uniformly D.toExtMetric Dn hK hepi hPc hPnc
    hPK hPnK hlimP hw.continuousOn (fun n => (hwn n).continuousOn) hlimw
  have hwfin : D.toExtMetric.weightedLen w P a b < ⊤ := hlow.trans_lt hfinite
  obtain ⟨z, hz, hmin⟩ := hK.exists_isMinOn ⟨P a, hPK (left_mem_Icc.mpr hab)⟩ hw.continuousOn
  have hm : ENNReal.ofReal (w z) ≠ 0 := (ENNReal.ofReal_pos.mpr (hpos z)).ne'
  have hprod : ENNReal.ofReal (w z) * D.toExtMetric.len P a b < ⊤ :=
    (ofReal_mul_curveLength_le_weightedLength (P := D.toExtMetric.pt ∘ P)
      (w := w ∘ D.toExtMetric.val) hab (fun t ht => hmin (hPK ht))).trans_lt hwfin
  have hvar : D.toExtMetric.len P a b < ⊤ := ENNReal.lt_top_of_mul_ne_top_right hprod.ne hm
  have hmetric := metricContinuous_of_euclideanContinuous_of_finiteVariation D hc hb hPc hvar
  exact ⟨⟨hab, hmetric⟩, (D.toExtMetric.len_weighted w
    (hw.comp (sv12_continuous_val D hb)) hpos hmetric).le.trans hlow⟩

/-- SV-12.12: every finite limiting path has weighted recoveries in every
prescribed open neighborhood. Rational endpoints, when prescribed, are fixed
for every recovery path. The construction uses the very same unweighted
recoveries inside a compact rational-polycube buffer. -/
theorem exists_weighted_recovery
    (D : LSCMetric (Space d)) (Dn : ℕ → ExtMetric (Space d))
    (hb : MetricBallsBoundedInput D.toExtMetric)
    (hvaln : ∀ n, Continuous (Dn n).val)
    (hepi : EpigraphConvergenceInput Dn D.toExtMetric)
    (hrec : FinitePathRecoveryInput Dn D.toExtMetric)
    {w : Space d → ℝ} {wn : ℕ → Space d → ℝ}
    (hw : Continuous w) (hwn : ∀ n, Continuous (wn n))
    (hpos : ∀ x, 0 < w x) (hposn : ∀ n x, 0 < wn n x)
    (hlimw : ∀ K : Set (Space d), IsCompact K → TendstoUniformlyOn wn w atTop K)
    {P : ℝ → Space d} {a b : ℝ}
    (hP : D.toExtMetric.IsCurve P a b) (hfin : D.toExtMetric.len P a b < ⊤)
    {O : Set (Space d)} (hO : IsOpen O) (hPO : MapsTo P (Icc a b) O) :
    ∃ Qn : ℕ → ℝ → Space d,
      (∀ n, (Dn n).IsCurve (Qn n) a b ∧ MapsTo (Qn n) (Icc a b) O) ∧
      TendstoUniformlyOn Qn P atTop (Icc a b) ∧
      Tendsto (fun n => ((Dn n).weighted (wn n)
        ((hwn n).comp (hvaln n)) (hposn n)).len (Qn n) a b) atTop
        (𝓝 ((D.toExtMetric.weighted w (hw.comp (sv12_continuous_val D hb)) hpos).len P a b)) ∧
      (∀ p : Fin d → ℚ, P a = HigherDimLFPP.ratPt p → ∀ n, Qn n a = P a) ∧
      (∀ q : Fin d → ℚ, P b = HigherDimLFPP.ratPt q → ∀ n, Qn n b = P b) := by
  have hval := sv12_continuous_val D hb
  have hPc : ContinuousOn P (Icc a b) := hval.comp_continuousOn hP.2
  have hconn : IsConnected (P '' Icc a b) :=
    (isConnected_Icc hP.1).image P hPc
  obtain ⟨V, _, hPV, hVO⟩ := exists_rationalPolycube_of_isCompact_isConnected
    (isCompact_Icc.image_of_continuousOn hPc) hconn hO hPO.image_subset
  have hPV' : MapsTo P (Icc a b) V.openSet := fun t ht => hPV ⟨t, ht, rfl⟩
  obtain ⟨Qn, hQn, hlimQ, hlenQ, hstart, hend⟩ := hrec P a b hP hfin
    V.openSet V.isOpen hPV'
  refine ⟨Qn, fun n => ⟨(hQn n).1, fun t ht => hVO (subset_closure ((hQn n).2 ht))⟩,
    hlimQ, ?_, hstart, hend⟩
  simp_rw [(Dn _).len_weighted (wn _) ((hwn _).comp (hvaln _)) (hposn _) (hQn _).1.2,
    D.toExtMetric.len_weighted w (hw.comp hval) hpos hP.2]
  exact weightedLen_tendsto_of_recovery D.toExtMetric Dn hval hvaln hw hwn hpos hposn
    hP (fun n => (hQn n).1) hfin V.isCompact_closure
    (fun t ht => subset_closure (hPV' ht))
    (fun n t ht => subset_closure ((hQn n).2 ht)) hepi hlimQ
    (hlimw _ V.isCompact_closure) hlenQ

end PositiveQMetric
