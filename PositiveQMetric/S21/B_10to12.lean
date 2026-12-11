import PositiveQMetric.S21.B_10Selector
import PositiveQMetric.S21.B_12Ledger

/-!
# From the selected discounted minimizer (SV-21.10) to the original path of SV-21.12

Theorem 13.46, paper p. 96, text lines 5082–5094 (SV-21.10 → SV-21.12 of the blueprint): the
restoration ledger of SV-21.12 runs on "its original selected discounted path", parametrized by
discounted arclength, while SV-21.7/10 select minimizers on `[0,1]` at constant speed `L_J`.

* `s21B_len_eq_of_lipschitz`: a curve on `[0,1]` with speed at most `L` and total length `L` has
  length exactly `L (t - s)` on every `[s,t]`;
* `s21BOriginalPath`: the unit-speed reparametrization `t ↦ P (t/L)` on `[0,L]` as an
  `S19.OriginalPath` (exact arclength, Euclidean continuity);
* `s21B_exists_constSpeed_selector`: SV-21.7's compact extraction applied to every discounted
  competitor `D_{h-f_J} = D.weighted (w J)`, keeping the constant-speed bound, with Euclidean
  continuity from the continuity of the metric-to-Euclidean identity (Lemma 13.1 for strong
  metrics, an a.s. property supplied by the caller as `hval`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped ENNReal NNReal
open LQGMetric.MetricGeometry

namespace PositiveQMetric

open S19

variable {X : Type*}

/-- **Constant speed.** Speed at most `L` on `[0,1]` and total length `L` force length
`L (t - s)` on every subinterval. -/
theorem s21B_len_eq_of_lipschitz (W : ExtMetric X) (P : ℝ → X) {L : ℝ} (hL : 0 ≤ L)
    (hlip : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      W (P s, P t) ≤ ENNReal.ofReal L * edist s t)
    (htot : W.len P 0 1 = ENNReal.ofReal L) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1) :
    W.len P s t = ENNReal.ofReal (L * (t - s)) := by
  have hLip : LipschitzOnWith L.toNNReal (W.pt ∘ P) (Icc 0 1) := by
    intro u hu v hv
    change W (P u, P v) ≤ (L.toNNReal : ℝ≥0∞) * edist u v
    exact hlip u hu v hv
  have hupper : ∀ u v, 0 ≤ u → u ≤ v → v ≤ 1 → W.len P u v ≤ ENNReal.ofReal (L * (v - u)) := by
    intro u v hu huv hv
    calc W.len P u v = eVariationOn ((W.pt ∘ P) ∘ id) (Icc u v) := rfl
      _ ≤ (L.toNNReal : ℝ≥0∞) * eVariationOn id (Icc u v) :=
          (hLip.mono (Icc_subset_Icc hu hv)).comp_eVariationOn_le (mapsTo_id _)
      _ = ENNReal.ofReal (L * (v - u)) := by
          rw [eVariationOn_id_Icc, ENNReal.ofReal_mul hL]
          rfl
  refine le_antisymm (hupper s t hs hst ht) ?_
  have h1 := W.len_add P hs hst
  have h2 := W.len_add P (hs.trans hst) ht
  have ha := hupper 0 s le_rfl hs (hst.trans ht)
  have hc := hupper t 1 (hs.trans hst) ht le_rfl
  have hb := hupper s t hs hst ht
  have hfa : W.len P 0 s ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top ha
  have hfb : W.len P s t ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hb
  have hfc : W.len P t 1 ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hc
  have htot' : (W.len P 0 s).toReal + (W.len P s t).toReal + (W.len P t 1).toReal = L := by
    rw [← ENNReal.toReal_add hfa hfb, h1, ← ENNReal.toReal_add (h1 ▸ ENNReal.add_ne_top.mpr
      ⟨hfa, hfb⟩) hfc, h2, htot, ENNReal.toReal_ofReal hL]
  have hra : (W.len P 0 s).toReal ≤ L * (s - 0) :=
    ENNReal.toReal_le_of_le_ofReal (mul_nonneg hL (by linarith)) ha
  have hrc : (W.len P t 1).toReal ≤ L * (1 - t) :=
    ENNReal.toReal_le_of_le_ofReal (mul_nonneg hL (by linarith)) hc
  rw [← ENNReal.ofReal_toReal hfb]
  exact ENNReal.ofReal_le_ofReal (by nlinarith)

/-- The unit-speed reparametrization of a constant-speed minimizer as an S19 original path. -/
def s21BOriginalPath [TopologicalSpace X] (W : ExtMetric X) (P : ℝ → X) {L : ℝ} (hL : 0 < L)
    (hcont : ContinuousOn P (Icc 0 1)) (hP : W.IsCurve P 0 1)
    (hlip : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      W (P s, P t) ≤ ENNReal.ofReal L * edist s t)
    (htot : W.len P 0 1 = ENNReal.ofReal L) : OriginalPath W where
  duration := L
  duration_nonneg := hL.le
  curve := fun t => P (t / L)
  metric_curve := by
    refine ⟨hL.le, hP.2.comp (continuousOn_id.div_const L) fun t ht => ?_⟩
    exact ⟨div_nonneg ht.1 hL.le, (div_le_one hL).mpr ht.2⟩
  continuous := by
    refine hcont.comp (continuousOn_id.div_const L) fun t ht => ?_
    exact ⟨div_nonneg ht.1 hL.le, (div_le_one hL).mpr ht.2⟩
  arclength := by
    intro u v hu huv hv
    have hmono : MonotoneOn (fun t : ℝ => t / L) (Icc u v) :=
      fun a _ b _ hab => div_le_div_of_nonneg_right hab hL.le
    have hrep := curveLength_comp_of_continuousOn_monotoneOn (W.pt ∘ P)
      (φ := fun t : ℝ => t / L) huv (continuousOn_id.div_const L) hmono
    have heq : W.len (fun t => P (t / L)) u v = W.len P (u / L) (v / L) := hrep
    rw [heq, s21B_len_eq_of_lipschitz W P hL.le hlip htot (div_nonneg hu hL.le)
      (div_le_div_of_nonneg_right huv hL.le) ((div_le_one hL).mpr hv)]
    congr 1
    field_simp

theorem s21BOriginalPath_zero [TopologicalSpace X] (W : ExtMetric X) (P : ℝ → X) {L : ℝ}
    (hL : 0 < L) (hcont : ContinuousOn P (Icc 0 1)) (hP : W.IsCurve P 0 1)
    (hlip : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      W (P s, P t) ≤ ENNReal.ofReal L * edist s t)
    (htot : W.len P 0 1 = ENNReal.ofReal L) :
    (s21BOriginalPath W P hL hcont hP hlip htot).curve 0 = P 0 := by
  simp [s21BOriginalPath]

theorem s21BOriginalPath_end [TopologicalSpace X] (W : ExtMetric X) (P : ℝ → X) {L : ℝ}
    (hL : 0 < L) (hcont : ContinuousOn P (Icc 0 1)) (hP : W.IsCurve P 0 1)
    (hlip : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      W (P s, P t) ≤ ENNReal.ofReal L * edist s t)
    (htot : W.len P 0 1 = ENNReal.ofReal L) :
    (s21BOriginalPath W P hL hcont hP hlip htot).curve
      (s21BOriginalPath W P hL hcont hP hlip htot).duration = P 1 := by
  simp [s21BOriginalPath, hL.ne']

theorem s21BOriginalPath_mapsTo [TopologicalSpace X] (W : ExtMetric X) (P : ℝ → X) {L : ℝ}
    (hL : 0 < L) (hcont : ContinuousOn P (Icc 0 1)) (hP : W.IsCurve P 0 1)
    (hlip : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      W (P s, P t) ≤ ENNReal.ofReal L * edist s t)
    (htot : W.len P 0 1 = ENNReal.ofReal L) {K : Set X} (hK : MapsTo P (Icc 0 1) K) :
    ∀ t ∈ Icc (0 : ℝ) (s21BOriginalPath W P hL hcont hP hlip htot).duration,
      (s21BOriginalPath W P hL hcont hP hlip htot).curve t ∈ K := by
  intro t ht
  exact hK ⟨div_nonneg ht.1 hL.le, (div_le_one hL).mpr ht.2⟩

variable [MetricSpace X]

/-- **SV-21.7 for every discounted competitor, with constant speed.** For lower-semicontinuous
discounted competitors `DJ J = D.weighted (w J)` with finite constrained endpoint-set distances
`L_J` in compact `K`, and a continuous metric-to-Euclidean identity for `D` (`hval`), each `J`
has a Euclidean-continuous minimizer on `[0,1]` from `K₁` to `K₂` in `K`, of speed at most `L_J`
and weighted length `L_J`. -/
theorem s21B_exists_constSpeed_selector (D : ExtMetric X) (hval : Continuous D.val)
    {ι : Type*} (w : Finset ι → X → ℝ) (hw : ∀ J, Continuous (w J ∘ D.val))
    (hpos : ∀ J x, 0 < w J x) (DJ : Finset ι → LSCMetric X)
    (hDJ : ∀ J, (DJ J).toExtMetric = D.weighted (w J) (hw J) (hpos J))
    {K K₁ K₂ : Set X} (hK : IsCompact K) (hK₁ : IsClosed K₁) (hK₂ : IsClosed K₂)
    (hK₁K : K₁ ⊆ K) (hK₂K : K₂ ⊆ K)
    (hfin : ∀ J, (⨅ x ∈ K₁, ⨅ y ∈ K₂, D.weightedDistOn (w J) K (x, y)) < ⊤) :
    ∃ sel : Finset ι → ℝ → X, ∀ J,
      ContinuousOn (sel J) (Icc 0 1) ∧
      (D.weighted (w J) (hw J) (hpos J)).IsCurve (sel J) 0 1 ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
        D.weighted (w J) (hw J) (hpos J) (sel J s, sel J t) ≤
          ENNReal.ofReal (⨅ x ∈ K₁, ⨅ y ∈ K₂, D.weightedDistOn (w J) K (x, y)).toReal *
            edist s t) ∧
      (D.weighted (w J) (hw J) (hpos J)).len (sel J) 0 1 =
        ENNReal.ofReal (⨅ x ∈ K₁, ⨅ y ∈ K₂, D.weightedDistOn (w J) K (x, y)).toReal ∧
      MapsTo (sel J) (Icc 0 1) K ∧ sel J 0 ∈ K₁ ∧ sel J 1 ∈ K₂ := by
  have hex : ∀ J, ∃ P : ℝ → X,
      ContinuousOn P (Icc 0 1) ∧
      (D.weighted (w J) (hw J) (hpos J)).IsCurve P 0 1 ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
        D.weighted (w J) (hw J) (hpos J) (P s, P t) ≤
          ENNReal.ofReal (⨅ x ∈ K₁, ⨅ y ∈ K₂, D.weightedDistOn (w J) K (x, y)).toReal *
            edist s t) ∧
      (D.weighted (w J) (hw J) (hpos J)).len P 0 1 =
        ENNReal.ofReal (⨅ x ∈ K₁, ⨅ y ∈ K₂, D.weightedDistOn (w J) K (x, y)).toReal ∧
      MapsTo P (Icc 0 1) K ∧ P 0 ∈ K₁ ∧ P 1 ∈ K₂ := by
    intro J
    set W := D.weighted (w J) (hw J) (hpos J) with hW
    set Lw := ⨅ x ∈ K₁, ⨅ y ∈ K₂, D.weightedDistOn (w J) K (x, y) with hLw
    have hset : s21SetDist (DJ J).toExtMetric K K₁ K₂ = Lw := by
      rw [hDJ J]
      exact s21B_setDist_weighted D (w J) (hw J) (hpos J) hK₁K hK₂K
    obtain ⟨Pu, hP0, hP1, hspeed⟩ := s21_exists_constrained_minimizing_path (DJ J) hK hK₁ hK₂
      hK₁K hK₂K (by rw [hset]; exact hfin J)
    rw [hset] at hspeed
    have hLw : Lw = ENNReal.ofReal Lw.toReal := (ENNReal.ofReal_toReal (hfin J).ne).symm
    let Q : ℝ → X := fun t => (Pu (projIcc 0 1 zero_le_one t) : X)
    have hQ : ∀ (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1), Q s = (Pu ⟨s, hs⟩ : X) := by
      intro s hs
      simp [Q, projIcc_of_mem zero_le_one hs]
    have hlip : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
        W (Q s, Q t) ≤ ENNReal.ofReal Lw.toReal * edist s t := by
      intro s hs t ht
      have h := hspeed ⟨s, hs⟩ ⟨t, ht⟩
      rw [← hLw]
      have hWD : W (Q s, Q t) = DJ J ((Q s), (Q t)) := by
        rw [hW, ← hDJ J]; rfl
      rw [hWD, hQ s hs, hQ t ht]
      exact h.trans_eq (by rw [Subtype.edist_eq])
    have hLip : LipschitzOnWith Lw.toReal.toNNReal (W.pt ∘ Q) (Icc 0 1) := by
      intro s hs t ht
      exact hlip s hs t ht
    have hcW : W.IsCurve Q 0 1 := ⟨zero_le_one, hLip.continuousOn⟩
    have hcont : ContinuousOn Q (Icc 0 1) :=
      (hval.comp (D.continuous_from_weighted (w J) (hw J) (hpos J))).comp_continuousOn hcW.2
    have hKQ : MapsTo Q (Icc 0 1) K := fun t _ => (Pu (projIcc 0 1 zero_le_one t)).property
    have hQ0 : Q 0 ∈ K₁ := by simpa [Q] using hP0
    have hQ1 : Q 1 ∈ K₂ := by simpa [Q] using hP1
    have hle : W.len Q 0 1 ≤ ENNReal.ofReal Lw.toReal := by
      calc W.len Q 0 1 = eVariationOn ((W.pt ∘ Q) ∘ id) (Icc 0 1) := rfl
        _ ≤ (Lw.toReal.toNNReal : ℝ≥0∞) * eVariationOn id (Icc (0 : ℝ) 1) :=
            hLip.comp_eVariationOn_le (mapsTo_id _)
        _ = ENNReal.ofReal Lw.toReal := by
            rw [eVariationOn_id_Icc, sub_zero, ENNReal.ofReal_one, mul_one]; rfl
    have hge : ENNReal.ofReal Lw.toReal ≤ W.len Q 0 1 := by
      rw [← hLw]
      calc Lw ≤ D.weightedDistOn (w J) K (Q 0, Q 1) :=
            (iInf₂_le _ hQ0).trans (iInf₂_le _ hQ1)
        _ = W.internal K (⟨Q 0, hK₁K hQ0⟩, ⟨Q 1, hK₂K hQ1⟩) :=
            (D.internal_weighted (w J) (hw J) (hpos J) K _ _).symm
        _ ≤ W.len Q 0 1 := W.internal_le_len K hcW hKQ
    exact ⟨Q, hcont, hcW, hlip, le_antisymm hle hge, hKQ, hQ0, hQ1⟩
  choose sel hsel using hex
  exact ⟨sel, hsel⟩

end PositiveQMetric

#print axioms PositiveQMetric.s21B_len_eq_of_lipschitz
#print axioms PositiveQMetric.s21BOriginalPath
#print axioms PositiveQMetric.s21B_exists_constSpeed_selector
