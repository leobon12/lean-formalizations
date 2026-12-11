import PositiveQMetric.Appendix.A9Limits
import HigherDimLQGMetric.Coord.WeightedLimit
import Mathlib.Topology.UnitInterval
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.ContinuousMap.Bounded.Basic

/-! # Weighted lengths in Lemma A.9 (paper pp. 103–104)

The length used here is the existing Darboux–Stieltjes `weightedLengthWith`.
The first theorem identifies it with the endpoint-distance formula displayed in
the paper, rather than introducing a new notion of weighted length.
-/

noncomputable section

open Set Filter Topology HigherDimLQGMetric BoundedContinuousFunction
open scoped ENNReal

namespace PositiveQMetric.Appendix

/-- Refining the distance sums inside each weighted piece gives the endpoint
lower sums displayed in the proof of Lemma A.9. This identity is purely algebraic. -/
theorem weightedLength_eq_partitionSup {X : Type*} (D : X → X → ℝ≥0∞)
    (w : X → ℝ) (P : ℝ → X) (a b : ℝ) :
    weightedLengthWith D w P a b =
      partitionSup (fun s t => infAlong w P s t * D (P s) (P t)) a b := by
  have hpiece (s t : ℝ) : infAlong w P s t * curveLengthWith D P s t ≤
      partitionSup (fun u v => infAlong w P u v * D (P u) (P v)) s t := by
    rw [curveLengthWith, partitionSup, ENNReal.mul_iSup]
    refine iSup_le fun q => ?_
    rw [IccPartition.sum, Finset.mul_sum]
    apply le_trans _ (le_partitionSup q)
    apply Finset.sum_le_sum
    intro j hj
    have hjn := Finset.mem_range.mp hj
    exact mul_le_mul' (infAlong_anti (q.mem_Icc hjn.le).1 (q.mem_Icc hjn).2) le_rfl
  apply le_antisymm
  · apply partitionSup_le
    intro p
    exact (Finset.sum_le_sum fun j _ => hpiece (p.t j) (p.t (j + 1))).trans
      (p.sum_partitionSup_le _)
  · apply partitionSup_mono
    intro s t _ hst _
    exact mul_le_mul' le_rfl (le_curveLengthWith hst)

/-- A fixed compact parameterization of a time-piece minimum. On increasing
endpoints this is exactly `infAlong`; its formula also makes continuity in the
two endpoints explicit. -/
def intervalWeightMin (f : ℝ → ℝ) (s t : ℝ) : ℝ≥0∞ :=
  ⨅ r : unitInterval, ENNReal.ofReal (f (s + (t - s) * (r : ℝ)))

theorem intervalWeightMin_eq_infAlong {X : Type*} (w : X → ℝ) (P : ℝ → X)
    {s t : ℝ} (hst : s ≤ t) :
    intervalWeightMin (fun u => w (P u)) s t = infAlong w P s t := by
  apply le_antisymm
  · apply le_infAlong
    intro u hu
    rcases hst.eq_or_lt with heq | hlt
    · have hu' : u = s := le_antisymm (heq ▸ hu.2) hu.1
      subst u
      exact (iInf_le (fun r : unitInterval =>
        ENNReal.ofReal (w (P (s + (t - s) * (r : ℝ))))) 0).trans_eq (by simp [heq])
    · let r : unitInterval := ⟨(u - s) / (t - s),
        div_nonneg (sub_nonneg.mpr hu.1) (sub_nonneg.mpr hst),
        (div_le_one (sub_pos.mpr hlt)).mpr (by linarith [hu.2])⟩
      have hr : s + (t - s) * (r : ℝ) = u := by
        dsimp [r]
        field_simp
        ring
      exact (iInf_le (fun r : unitInterval =>
        ENNReal.ofReal (w (P (s + (t - s) * (r : ℝ))))) r).trans_eq (by rw [hr])
  · apply le_iInf
    intro r
    apply infAlong_le
    constructor <;> nlinarith [r.property.1, r.property.2]

/-- A minimum over a compact time piece varies continuously with a jointly
continuous weight and with the two piece endpoints (Lemma A.9). -/
theorem continuous_intervalWeightMin {Z : Type*} [TopologicalSpace Z]
    (f : Z → ℝ → ℝ) (hf : Continuous (fun zu : Z × ℝ => f zu.1 zu.2)) :
    Continuous (fun zst : Z × (ℝ × ℝ) => intervalWeightMin (f zst.1) zst.2.1 zst.2.2) := by
  have heval : Continuous (fun p : (Z × (ℝ × ℝ)) × unitInterval =>
      ENNReal.ofReal (f p.1.1 (p.1.2.1 + (p.1.2.2 - p.1.2.1) * (p.2 : ℝ)))) := by
    apply ENNReal.continuous_ofReal.comp
    change Continuous ((fun zu : Z × ℝ => f zu.1 zu.2) ∘
      (fun p : (Z × (ℝ × ℝ)) × unitInterval =>
        (p.1.1, p.1.2.1 + (p.1.2.2 - p.1.2.1) * (p.2 : ℝ))))
    exact hf.comp ((continuous_fst.fst).prodMk (by fun_prop))
  have h := (isCompact_univ (X := unitInterval)).continuous_sInf
    (f := fun zst : Z × (ℝ × ℝ) => fun r : unitInterval =>
      ENNReal.ofReal (f zst.1 (zst.2.1 + (zst.2.2 - zst.2.1) * (r : ℝ)))) heval
  simpa only [intervalWeightMin, image_univ, sInf_range] using h

/-- Products of extended nonnegative lower-semicontinuous functions are lower
semicontinuous, including at zero and infinity. -/
theorem lowerSemicontinuous_ennreal_mul {Z : Type*} [TopologicalSpace Z]
    {f g : Z → ℝ≥0∞} (hf : LowerSemicontinuous f) (hg : LowerSemicontinuous g) :
    LowerSemicontinuous (fun z => f z * g z) := by
  apply lowerSemicontinuous_iff_le_liminf.mpr
  intro z
  exact (mul_le_mul' (lowerSemicontinuous_iff_le_liminf.mp hf z)
    (lowerSemicontinuous_iff_le_liminf.mp hg z)).trans ENNReal.le_liminf_mul

/-- Restrict the endpoint-minimum formula to a countable partition family. -/
theorem rationalPartitionSup_congr {g h : ℝ → ℝ → ℝ≥0∞} {a b : ℝ}
    (heq : ∀ s t, a ≤ s → s ≤ t → t ≤ b → g s t = h s t) :
    rationalPartitionSup g a b = rationalPartitionSup h a b := by
  apply iSup_congr
  intro p
  apply Finset.sum_congr rfl
  intro i hi
  obtain ⟨h1, h2, h3⟩ := p.toPartition.step (Finset.mem_range.mp hi)
  exact heq _ _ h1 h2 h3

private theorem continuous_timeWeightMin {X : Type*} [TopologicalSpace X]
    (w : X → ℝ) (P : ℝ → X) (hwP : Continuous (fun t => w (P t))) :
    Continuous (fun st : ℝ × ℝ => intervalWeightMin (fun u => w (P u)) st.1 st.2) := by
  have h := continuous_intervalWeightMin (fun _ : Unit => fun u => w (P u))
    (hwP.comp continuous_snd)
  exact h.comp ((continuous_const (y := ())).prodMk continuous_id)

/-- Lemma A.9 (pp. 103–104): the weighted length equals the countable
supremum of the minimum-weight endpoint-distance sums displayed in its proof. -/
theorem weightedLength_eq_rational {X : Type*} [TopologicalSpace X]
    (D : X → X → ℝ≥0∞)
    (hD : LowerSemicontinuous (fun xy : X × X => D xy.1 xy.2))
    (w : X → ℝ) (P : ℝ → X) (hP : Continuous P)
    (hwP : Continuous (fun t => w (P t))) (a b : ℝ) :
    weightedLengthWith D w P a b =
      rationalPartitionSup (fun s t => infAlong w P s t * D (P s) (P t)) a b := by
  rw [weightedLength_eq_partitionSup]
  calc
    partitionSup (fun s t => infAlong w P s t * D (P s) (P t)) a b =
        partitionSup (fun s t => intervalWeightMin (fun u => w (P u)) s t *
          D (P s) (P t)) a b := by
      apply partitionSup_congr
      intro s t _ hst _
      rw [intervalWeightMin_eq_infAlong w P hst]
    _ = rationalPartitionSup (fun s t => intervalWeightMin (fun u => w (P u)) s t *
        D (P s) (P t)) a b := by
      apply partitionSup_eq_rational
      exact lowerSemicontinuous_ennreal_mul
        (continuous_timeWeightMin w P hwP).lowerSemicontinuous
        (hD.comp ((hP.comp continuous_fst).prodMk (hP.comp continuous_snd)))
    _ = rationalPartitionSup (fun s t => infAlong w P s t * D (P s) (P t)) a b := by
      apply rationalPartitionSup_congr
      intro s t _ hst _
      rw [intervalWeightMin_eq_infAlong w P hst]

/-- The compact time-piece minimum is Borel for weights continuous in time
and measurable in the distance/curve coordinates. -/
theorem measurable_intervalWeightMin {Z : Type*} [MeasurableSpace Z]
    (f : Z → ℝ → ℝ) (hft : ∀ z, Continuous (f z))
    (hfm : ∀ t, Measurable (fun z => f z t)) (s t : ℝ) :
    Measurable (fun z => intervalWeightMin (f z) s t) := by
  have hm : Measurable (⨅ r : unitInterval,
      fun z => ENNReal.ofReal (f z (s + (t - s) * (r : ℝ)))) := by
    apply measurable_iInf_of_upperSemicontinuous
    · intro r
      exact (hfm (s + (t - s) * (r : ℝ))).ennreal_ofReal
    · intro z
      exact (ENNReal.continuous_ofReal.comp ((hft z).comp (by fun_prop))).upperSemicontinuous
  convert hm using 1
  funext z
  simp only [iInf_apply, intervalWeightMin]

/-- Lemma A.9: weighted length is Borel jointly in the distance, curve, and
continuous weight coordinates. Positive continuous weights are included. -/
theorem measurable_weightedLength {Z X : Type*} [MeasurableSpace Z]
    [TopologicalSpace X] [MeasurableSpace X]
    (D : Z → X → X → ℝ≥0∞) (w : Z → X → ℝ) (P : Z → ℝ → X) (a b : ℝ)
    (hDt : ∀ z, LowerSemicontinuous (fun xy : X × X => D z xy.1 xy.2))
    (hDm : Measurable (fun zxy : Z × (X × X) => D zxy.1 zxy.2.1 zxy.2.2))
    (hPt : ∀ z, Continuous (P z)) (hPm : ∀ t, Measurable (fun z => P z t))
    (hwt : ∀ z, Continuous (fun t => w z (P z t)))
    (hwm : ∀ t, Measurable (fun z => w z (P z t))) :
    Measurable (fun z => weightedLengthWith (D z) (w z) (P z) a b) := by
  simp_rw [weightedLength_eq_rational _ (hDt _) _ _ (hPt _) (hwt _) a b]
  unfold rationalPartitionSup IccPartition.sum
  apply Measurable.iSup
  intro p
  apply Finset.measurable_sum
  intro i hi
  have hst := (p.toPartition.step (Finset.mem_range.mp hi)).2.1
  have hm : Measurable (fun z => infAlong (w z) (P z)
      (p.toPartition.t i) (p.toPartition.t (i + 1))) := by
    simp_rw [← intervalWeightMin_eq_infAlong _ _ hst]
    exact measurable_intervalWeightMin (fun z t => w z (P z t)) hwt hwm _ _
  exact hm.mul (hDm.comp (measurable_id.prodMk
    ((hPm (p.toPartition.t i)).prodMk (hPm (p.toPartition.t (i + 1))))))

/-- Lemma A.9: weighted length is jointly lower semicontinuous in epigraph
distance coordinates and continuous weight/curve coordinates. -/
theorem lowerSemicontinuous_weightedLength {Z X : Type*} [TopologicalSpace Z]
    [TopologicalSpace X] (D : Z → X → X → ℝ≥0∞) (w : Z → X → ℝ)
    (P : Z → ℝ → X) (a b : ℝ)
    (hD : LowerSemicontinuous (fun zxy : Z × (X × X) => D zxy.1 zxy.2.1 zxy.2.2))
    (hP : Continuous (fun zt : Z × ℝ => P zt.1 zt.2))
    (hwP : Continuous (fun zt : Z × ℝ => w zt.1 (P zt.1 zt.2))) :
    LowerSemicontinuous (fun z => weightedLengthWith (D z) (w z) (P z) a b) := by
  have heq (z : Z) : weightedLengthWith (D z) (w z) (P z) a b =
      partitionSup (fun s t => intervalWeightMin (fun u => w z (P z u)) s t *
        D z (P z s) (P z t)) a b := by
    rw [weightedLength_eq_partitionSup]
    apply partitionSup_congr
    intro s t _ hst _
    rw [intervalWeightMin_eq_infAlong _ _ hst]
  simp_rw [heq]
  apply lowerSemicontinuous_partitionSup
  intro s t
  have hmin := (continuous_intervalWeightMin (fun z u => w z (P z u)) hwP).comp
    (continuous_id.prodMk (continuous_const (y := (s, t))))
  apply lowerSemicontinuous_ennreal_mul hmin.lowerSemicontinuous
  exact hD.comp (continuous_id.prodMk
    ((hP.comp (continuous_id.prodMk (continuous_const (y := s)))).prodMk
      (hP.comp (continuous_id.prodMk (continuous_const (y := t))))))

/-- Lemma A.9: uniform convergence of continuous weights along a compact
time piece implies convergence of their minima, including a singleton piece. -/
theorem infAlong_tendsto_of_uniform {X ι : Type*} {l : Filter ι}
    {w : X → ℝ} {wi : ι → X → ℝ} {P : ℝ → X} {Pi : ι → ℝ → X}
    {a b : ℝ} (hab : a ≤ b)
    (hi : ∀ i, ContinuousOn (fun t => wi i (Pi i t)) (Icc a b))
    (h : ContinuousOn (fun t => w (P t)) (Icc a b))
    (hlim : TendstoUniformlyOn (fun i t => wi i (Pi i t))
      (fun t => w (P t)) l (Icc a b)) :
    Tendsto (fun i => infAlong (wi i) (Pi i) a b) l (𝓝 (infAlong w P a b)) := by
  let F : ι → (Icc a b →ᵇ ℝ) := fun i => mkOfCompact
    ⟨fun t => wi i (Pi i t), (hi i).comp_continuous continuous_subtype_val fun t => t.property⟩
  let f : Icc a b →ᵇ ℝ := mkOfCompact
    ⟨fun t => w (P t), h.comp_continuous continuous_subtype_val fun t => t.property⟩
  have hF : Tendsto F l (𝓝 f) :=
    BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mpr
      (tendstoUniformlyOn_iff_tendstoUniformly_comp_coe.mp hlim)
  have hc : Continuous (fun g : Icc a b →ᵇ ℝ => ⨅ t : Icc a b, g t) := by
    have heval : Continuous (fun gt : (Icc a b →ᵇ ℝ) × Icc a b => gt.1 gt.2) :=
      ContinuousEval.continuous_eval
    simpa only [image_univ, sInf_range] using
      (isCompact_univ (X := Icc a b)).continuous_sInf
        (f := fun g : Icc a b →ᵇ ℝ => fun t : Icc a b => g t) heval
  have hm := ENNReal.tendsto_ofReal ((hc.tendsto f).comp hF)
  dsimp [F, f] at hm
  simpa only [← ofReal_iInf_eq_infAlong hab] using hm

/-- Weighted finite-partition lower semicontinuity, allowing the weights
themselves to vary. This is the varying-weight extension of the reused
`weightedLengthWith_le_liminf_of_piecewise`. -/
theorem weightedLength_le_liminf_of_increments {X ι : Type*} {l : Filter ι} [l.NeBot]
    {D : X → X → ℝ≥0∞} {Di : ι → X → X → ℝ≥0∞}
    {w : X → ℝ} {wi : ι → X → ℝ} {P : ℝ → X} {Pi : ι → ℝ → X} {a b : ℝ}
    (hweight : ∀ s t, a ≤ s → s ≤ t → t ≤ b →
      Tendsto (fun i => infAlong (wi i) (Pi i) s t) l (𝓝 (infAlong w P s t)))
    (hinc : ∀ s t, a ≤ s → s ≤ t → t ≤ b →
      D (P s) (P t) ≤ liminf (fun i => Di i (Pi i s) (Pi i t)) l) :
    weightedLengthWith D w P a b ≤
      liminf (fun i => weightedLengthWith (Di i) (wi i) (Pi i) a b) l := by
  let E : (X × ℝ) → (X × ℝ) → ℝ≥0∞ := fun x y => D x.1 y.1
  let Ei : ι → (X × ℝ) → (X × ℝ) → ℝ≥0∞ := fun i x y => Di i x.1 y.1
  let Q : ℝ → X × ℝ := fun t => (P t, w (P t))
  let Qi : ι → ℝ → X × ℝ := fun i t => (Pi i t, wi i (Pi i t))
  apply weightedLengthWith_le_liminf_of_piecewise
    (δ := E) (δi := Ei) (w := Prod.snd) (P := Q) (Pi := Qi)
  · exact hweight
  · intro s t has hst htb
    apply curveLength_le_liminf_of_increments
    intro u v hsu huv hvt
    exact hinc u v (has.trans hsu) huv (hvt.trans htb)

/-- Uniformly converging weights evaluated along uniformly converging curves
converge uniformly on a common compact range. Only the limiting weight needs
continuity for this composition step. -/
theorem weightsAlong_tendstoUniformlyOn {X ι : Type*} [MetricSpace X] {l : Filter ι}
    {K : Set X} (hK : IsCompact K) {w : X → ℝ} {wi : ι → X → ℝ}
    {P : ℝ → X} {Pi : ι → ℝ → X} {a b : ℝ}
    (hw : ContinuousOn w K) (hwi : TendstoUniformlyOn wi w l K)
    (hP : TendstoUniformlyOn Pi P l (Icc a b))
    (hPK : ∀ t ∈ Icc a b, P t ∈ K) (hPiK : ∀ i t, t ∈ Icc a b → Pi i t ∈ K) :
    TendstoUniformlyOn (fun i t => wi i (Pi i t)) (fun t => w (P t)) l (Icc a b) := by
  have huc := hK.uniformContinuousOn_of_continuous hw
  rw [Metric.tendstoUniformlyOn_iff] at hwi hP ⊢
  intro ε hε
  obtain ⟨δ, hδ, hwδ⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / 2) (by positivity)
  filter_upwards [hwi (ε / 2) (by positivity), hP δ hδ] with i hiw hiP
  intro t ht
  have h₁ := hwδ (P t) (hPK t ht) (Pi i t) (hPiK i t ht) (hiP t ht)
  have h₂ := hiw (Pi i t) (hPiK i t ht)
  exact (dist_triangle _ (w (Pi i t)) _).trans_lt
    (by linarith : dist (w (P t)) (w (Pi i t)) + dist (w (Pi i t)) (wi i (Pi i t)) < ε)

/-- Lemma A.9 (pp. 103–104): weighted length is lower semicontinuous for
epigraph distance convergence, uniform curve convergence, and weights converging
uniformly on their common compact range. Positivity and rectifiability may be
imposed as in the source; the lower inequality also holds for infinite lengths. -/
theorem weightedLength_le_liminf_of_epigraph {X : Type*} [MetricSpace X]
    {D : X → X → ℝ≥0∞} {Dn : ℕ → X → X → ℝ≥0∞}
    {w : X → ℝ} {wn : ℕ → X → ℝ} {P : ℝ → X} {Pn : ℕ → ℝ → X}
    {K : Set X} (hK : IsCompact K) {a b : ℝ}
    (hD : SupercriticalLQGUniqueness.LSCTendsto
      (fun n xy => (Dn n xy.1 xy.2 : EReal)) (fun xy => (D xy.1 xy.2 : EReal)))
    (hP : ContinuousOn P (Icc a b)) (hPn : ∀ n, ContinuousOn (Pn n) (Icc a b))
    (hPK : ∀ t ∈ Icc a b, P t ∈ K) (hPnK : ∀ n t, t ∈ Icc a b → Pn n t ∈ K)
    (hlimP : TendstoUniformlyOn Pn P atTop (Icc a b))
    (hw : ContinuousOn w K) (hwn : ∀ n, ContinuousOn (wn n) K)
    (hlimw : TendstoUniformlyOn wn w atTop K) :
    weightedLengthWith D w P a b ≤
      liminf (fun n => weightedLengthWith (Dn n) (wn n) (Pn n) a b) atTop := by
  have hprofile := weightsAlong_tendstoUniformlyOn hK hw hlimw hlimP hPK hPnK
  apply weightedLength_le_liminf_of_increments
  · intro s t has hst htb
    have hsub : Icc s t ⊆ Icc a b := Icc_subset_Icc has htb
    exact infAlong_tendsto_of_uniform hst
      (fun n => ((hwn n).comp (hPn n) (hPnK n)).mono hsub)
      ((hw.comp hP hPK).mono hsub) (hprofile.mono hsub)
  · intro s t has hst htb
    exact epigraph_distance_lower hD
      (hlimP.tendsto_at ⟨has, hst.trans htb⟩) (hlimP.tendsto_at ⟨has.trans hst, htb⟩)

/-- The fixed positive continuous weight case of Lemma A.9. The more general
theorem also covers nonnegative continuous weights and infinite lengths. -/
theorem weightedLength_le_liminf_of_epigraph_fixedWeight {X : Type*} [MetricSpace X]
    {D : X → X → ℝ≥0∞} {Dn : ℕ → X → X → ℝ≥0∞}
    {w : X → ℝ} {P : ℝ → X} {Pn : ℕ → ℝ → X}
    {K : Set X} (hK : IsCompact K) {a b : ℝ}
    (hD : SupercriticalLQGUniqueness.LSCTendsto
      (fun n xy => (Dn n xy.1 xy.2 : EReal)) (fun xy => (D xy.1 xy.2 : EReal)))
    (hP : ContinuousOn P (Icc a b)) (hPn : ∀ n, ContinuousOn (Pn n) (Icc a b))
    (hPK : ∀ t ∈ Icc a b, P t ∈ K) (hPnK : ∀ n t, t ∈ Icc a b → Pn n t ∈ K)
    (hlimP : TendstoUniformlyOn Pn P atTop (Icc a b)) (hw : ContinuousOn w K) :
    weightedLengthWith D w P a b ≤
      liminf (fun n => weightedLengthWith (Dn n) w (Pn n) a b) atTop := by
  exact weightedLength_le_liminf_of_epigraph hK hD hP hPn hPK hPnK hlimP hw
    (fun _ => hw) (by
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      exact Eventually.of_forall fun _ _ _ => by simpa using hε)

end PositiveQMetric.Appendix
