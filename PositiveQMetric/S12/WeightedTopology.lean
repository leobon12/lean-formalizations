import PositiveQMetric.Metric.Weighted
import PositiveQMetric.S12.Inputs

/-!
# SV-12.9: the topology and path classes of a positive weighting

Lemma 12.15 and display (12.9), paper pp. 47–48, text lines 2550–2574.
The distance, length and arclength integral are the shared `ExtMetric` objects.
The proof of the reverse topology direction uses near-minimal paths in the
original length metric, without any ambient continuity of its distance.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal

namespace PositiveQMetric.ExtMetric
open LQGMetric.MetricGeometry HigherDimLQGMetric
variable {α : Type*}

/-- Local upper comparison, with no global bounds on the weight. -/
theorem exists_weightedDist_le_mul (D : ExtMetric α) (hD : D.IsLength)
    (w : α → ℝ) (hw : Continuous (w ∘ D.val)) (x : α) :
    ∃ ρ : ℝ≥0∞, 0 < ρ ∧ ∀ y, D (x, y) < ρ →
      D.weightedDistOn w univ (x, y) ≤ ENNReal.ofReal (w x + 1) * D (x, y) := by
  have hev : ∀ᶠ y in 𝓝 (D.pt x), (w ∘ D.val) y < w x + 1 :=
    hw.continuousAt.eventually (gt_mem_nhds (by change w x < w x + 1; linarith))
  obtain ⟨R, hR, hball⟩ := EMetric.mem_nhds_iff.mp hev
  obtain ⟨ε₀, -, hε₀, hε₀R⟩ := ENNReal.lt_iff_exists_real_btwn.mp
    (ENNReal.half_pos hR.ne')
  refine ⟨R / 2, ENNReal.half_pos hR.ne', fun y hy => ?_⟩
  refine le_mul_of_forall_lt_add ENNReal.ofReal_ne_top
    (ENNReal.ofReal_pos.mp hε₀) fun ε hε hεε₀ => ?_
  have hxyfin : D (x, y) ≠ ⊤ := ne_top_of_lt hy
  have happrox : internalEDist univ (D.pt x) (D.pt y) <
      D (x, y) + ENNReal.ofReal ε := by
    rw [hD x y]
    exact ENNReal.lt_add_right hxyfin (ENNReal.ofReal_pos.mpr hε).ne'
  obtain ⟨γ, hγ⟩ := iInf_lt_iff.mp happrox
  have hlenR : pathLength γ.1 < R := by
    calc pathLength γ.1 < D (x, y) + ENNReal.ofReal ε := hγ
      _ < R / 2 + R / 2 := ENNReal.add_lt_add hy
        ((ENNReal.ofReal_le_ofReal hεε₀.le).trans_lt hε₀R)
      _ = R := ENNReal.add_halves R
  have hbound : ∀ t ∈ Icc (0 : ℝ) 1,
      (w ∘ D.val) (γ.1.extend t) ≤ w x + 1 := by
    intro t ht
    have hd : γ.1.extend t ∈ Metric.eball (D.pt x) R := by
      rw [Metric.mem_eball, edist_comm]
      simpa only [Path.extend_zero] using
        ((edist_le_curveLength γ.1.extend ht.1).trans
          (curveLength_mono γ.1.extend le_rfl ht.2)).trans_lt hlenR
    exact (hball hd).le
  change weylDistOn (w ∘ D.val) (D.pt '' univ) (D.pt x) (D.pt y) ≤ _
  calc weylDistOn (w ∘ D.val) (D.pt '' univ) (D.pt x) (D.pt y)
      ≤ weightedLength (w ∘ D.val) γ.1.extend 0 1 :=
      weylDistOn_le (S := D.pt '' univ) γ.1.continuous_extend.continuousOn
        (Path.extend_zero _) (Path.extend_one _)
        (fun t _ => ⟨D.val (γ.1.extend t), mem_univ _, rfl⟩)
    _ ≤ ENNReal.ofReal (w x + 1) * pathLength γ.1 :=
      weightedLength_le_ofReal_mul_curveLength hbound
    _ ≤ ENNReal.ofReal (w x + 1) * (D (x, y) + ENNReal.ofReal ε) :=
      mul_le_mul' le_rfl hγ.le

/-- Original metric continuity implies weighted metric continuity. -/
theorem continuous_to_weighted (D : ExtMetric α) (hD : D.IsLength)
    (w : α → ℝ) (hw : Continuous (w ∘ D.val)) (hpos : ∀ x, 0 < w x) :
    Continuous ((D.weighted w hw hpos).pt ∘ D.val) := by
  refine EMetric.continuous_iff.mpr fun x ε hε => ?_
  obtain ⟨ρ, hρ, hle⟩ := D.exists_weightedDist_le_mul hD w hw (D.val x)
  let K := ENNReal.ofReal (w (D.val x) + 1)
  have hK1 : K + 1 ≠ ⊤ := by simp [K]
  have hK0 : K + 1 ≠ 0 := by simp
  refine ⟨min ρ (ε / (K + 1)),
    lt_min hρ (ENNReal.div_pos_iff.mpr ⟨hε.ne', hK1⟩), fun y hy => ?_⟩
  rw [edist_comm] at hy ⊢
  calc _ ≤ K * D (D.val x, D.val y) := hle _ (hy.trans_le (min_le_left _ _))
    _ ≤ (K + 1) * D (D.val x, D.val y) := mul_le_mul' le_self_add le_rfl
    _ < (K + 1) * (ε / (K + 1)) :=
      ENNReal.mul_lt_mul_right hK0 hK1 (hy.trans_le (min_le_right _ _))
    _ = ε := ENNReal.mul_div_cancel hK0 hK1

/-- The two genuine extended metric topologies agree. -/
def weightedHomeomorph (D : ExtMetric α) (hD : D.IsLength)
    (w : α → ℝ) (hw : Continuous (w ∘ D.val)) (hpos : ∀ x, 0 < w x) :
    D.Space ≃ₜ (D.weighted w hw hpos).Space where
  toFun := (D.weighted w hw hpos).pt ∘ D.val
  invFun := D.pt ∘ (D.weighted w hw hpos).val
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl
  continuous_toFun := D.continuous_to_weighted hD w hw hpos
  continuous_invFun := D.continuous_from_weighted w hw hpos

/-- Curve continuity is the same for the two metrics. -/
theorem continuousOn_weighted_iff (D : ExtMetric α) (hD : D.IsLength)
    (w : α → ℝ) (hw : Continuous (w ∘ D.val)) (hpos : ∀ x, 0 < w x)
    {P : ℝ → α} {s : Set ℝ} :
    ContinuousOn ((D.weighted w hw hpos).pt ∘ P) s ↔ ContinuousOn (D.pt ∘ P) s := by
  constructor
  · exact fun h => (D.continuous_from_weighted w hw hpos).comp_continuousOn h
  · exact fun h => (D.continuous_to_weighted hD w hw hpos).comp_continuousOn h

/-- Display (12.9), with the admissibility and finiteness assertions required
before the arclength integral can be used. -/
theorem weighted_metricLength_eq (D : ExtMetric α)
    (w : α → ℝ) (hw : Continuous (w ∘ D.val)) (hpos : ∀ x, 0 < w x)
    {P : ℝ → α} {a b : ℝ} (hab : a ≤ b)
    (hP : ContinuousOn ((D.weighted w hw hpos).pt ∘ P) (Icc a b))
    (hfin : (D.weighted w hw hpos).len P a b < ⊤) :
    ContinuousOn (D.pt ∘ P) (Icc a b) ∧ D.len P a b < ⊤ ∧
      (D.weighted w hw hpos).len P a b = D.weightedLen w P a b := by
  have hc : ContinuousOn (D.pt ∘ P) (Icc a b) :=
    (D.continuous_from_weighted w hw hpos).comp_continuousOn hP
  have heq := D.len_weighted w hw hpos hc
  refine ⟨hc, ?_, heq⟩
  obtain ⟨m, M, hm, hbounds⟩ := exists_bounds_along (U := univ)
    hw.continuousOn (fun x _ => hpos (D.val x)) hab hc (mapsTo_univ _ _)
  by_contra hinf
  have htop : D.len P a b = ⊤ := top_unique (not_lt.mp hinf)
  have hwtop : D.weightedLen w P a b = ⊤ := weightedLength_eq_top hm hab
    (fun t ht => (hbounds t ht).1) htop
  exact (ne_top_of_lt hfin) (heq.trans hwtop)

end PositiveQMetric.ExtMetric

namespace PositiveQMetric
variable {α : Type*} [MetricSpace α] [ProperSpace α]

/-- The source metric topology controls Euclidean topology, using the already
proved ambient-lsc and bounded-ball adapter. -/
theorem sv12_continuous_val (D : LSCMetric α)
    (hb : MetricBallsBoundedInput D.toExtMetric) : Continuous D.toExtMetric.val := by
  apply D.continuous_val_of_bounded_balls
  intro x
  convert hb x 1 (by simp) using 1
  ext y
  change D.toExtMetric (y, x) ≤ 1 ↔ D.toExtMetric (x, y) ≤ 1
  rw [D.toExtMetric.comm y x]

/-- Compactness of the Euclidean image of every weighted-continuous path. -/
theorem sv12_weighted_path_compact (D : LSCMetric α)
    (hb : MetricBallsBoundedInput D.toExtMetric) (w : α → ℝ)
    (hw : Continuous w) (hpos : ∀ x, 0 < w x) {P : ℝ → α} {a b : ℝ}
    (hP : ContinuousOn ((D.toExtMetric.weighted w
      (hw.comp (sv12_continuous_val D hb)) hpos).pt ∘ P) (Icc a b)) :
    IsCompact (P '' Icc a b) := by
  apply isCompact_Icc.image_of_continuousOn
  exact (sv12_continuous_val D hb).comp_continuousOn
    ((D.toExtMetric.continuous_from_weighted w
      (hw.comp (sv12_continuous_val D hb)) hpos).comp_continuousOn hP)

end PositiveQMetric
