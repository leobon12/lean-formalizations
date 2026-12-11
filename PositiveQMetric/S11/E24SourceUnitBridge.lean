import PositiveQMetric.S11.E24SourceUnitStdT
import PositiveQMetric.S10.B_16Curve
import PositiveQMetric.Interfaces.I07CloseResidual
import PositiveQMetric.S03.DistanceLaws
import PositiveQMetric.S10.BridgedCore
import PositiveQMetric.S12.FineLocality

/-!
# From PR-SV-10's SV-10.16 event to S11's standard-template events

Packet PR-SV-11 round 8. PR-SV-10's `s10b_local_metric_event_curves_either` states SV-10.16 for
every finite-length arm of the actual LFPP metric `s10bFieldMetric ξ ψ`, in either orientation.
This file translates its conclusion into S11's events on the standard template.

* `stdAnnulus d = (0, 2, 3)`. Its buffer `1 < |·|_∞ < 6` contains the arm band and the menu point,
  and lies in the working set (`std_band_subset_buffer`, `stdM0_mem_buffer`,
  `buffer_subset_std_work`).
* S11's metric is `a_s⁻¹` times PR-SV-10's (`s10D_le`): arms transfer with lengths scaled by `a_s`
  (`std_arm_to_s10`). Internal distances on the buffer are `a_s⁻¹ · weightedDistanceIn`
  (`prelimit_internal_eq_wdi`), so finite internal distances give actual paths
  (`exists_path_of_internal_lt`).
* `std_events_of_s10`: deterministic, at one cutoff and one field. PR-SV-10's crossing,
  attachment and two-arm clauses, plus a bound `T` on the internal distances from the finite set
  `S` to the menu point, give S11's events with constant `max (ε + T/A) C`.
* `stdT_of_cappedMenu`: `S11StdProp112FineT p γ` from `S10BCappedMenuInput` (the input of
  `s10b_local_metric_event_curves_either`) for the source model's fine field, plus a tightness bound
  for the menu point (`StdMenuTight`).
* `stdMenuTight_of_moment`: Markov reduces `StdMenuTight` to a moment bound (`StdMenuMoment`, the
  shape of (7.4), SV-07.7, for the geometries `(x, (2,…,2); buffer)`).
* `S11StdCappedInput p`: the remaining input in PR-SV-10's terms (`.stdT`, `.of_moment`).
  `s11StdCappedInput_of_s10br` derives its capped-menu half from the hypotheses of PR-SV-10's
  `s10br_cappedMenu` on the source model and the standard annulus; `s11StdCappedInput_of_residual`
  from those of route (b), `i07c_cappedMenu_of_residual`, in any normalizer `b`, plus
  `StdMenuMoment`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ENNReal NNReal
open HigherDimLFPP (Rd ratPt)
open LQGMetric.MetricGeometry

namespace PositiveQMetric.S11

open Assembly Interfaces

/-! ### The standard annulus -/

/-- The annulus `(0, 2, 3)` of the standard template. -/
def stdAnnulus (d : ℕ) : Annulus d := ⟨0, ⟨2, by norm_num⟩, ⟨3, by norm_num⟩, by norm_num⟩

/-- The standard menu point `(2, …, 2)`, as a rational code. -/
def stdQ0 (d : ℕ) : Fin d → ℚ := fun i => (0 : Fin d → ℚ) i + (1 / 2 : ℚ) ^ 0 * 2

theorem stdQ0_mem (d : ℕ) : stdQ0 d ∈ stdMenu d 0 0 := Finset.mem_singleton_self _

theorem ratPt_stdQ0_apply {d : ℕ} (i : Fin d) : ratPt (stdQ0 d) i = 2 := by
  simp [ratPt, stdQ0]

theorem openSet_zero_eq_box {d : ℕ} (r : {r : ℚ // 0 < r}) :
    RationalCube.openSet ((0 : Fin d → ℚ), r) = box (r.1 : ℝ) (0 : Space d) := by
  ext x
  simp [RationalCube.openSet, HigherDimLFPP.DGZ.obox, box, ratPt]

theorem std_inner_frontier (d : ℕ) :
    frontier (s11AnnularInner stdA0 (s11DyadicAnnulus (0 : Fin d → ℚ) 0)).openSet =
      i07cInner (stdAnnulus d) := by
  rw [s11AnnularInner_unit, openSet_zero_eq_box]
  simp [i07cInner, stdAnnulus, stdA0]

theorem std_outer_frontier (d : ℕ) :
    frontier (s11AnnularOuter stdB0 (s11DyadicAnnulus (0 : Fin d → ℚ) 0)).openSet =
      i07cOuter (stdAnnulus d) := by
  rw [s11AnnularOuter_unit, openSet_zero_eq_box]
  simp [i07cOuter, stdAnnulus, stdB0]

/-- Points with a coordinate of size `> 1` are outside the closure of `box 1 0`. -/
theorem not_mem_closure_box_one {d : ℕ} {x : Space d} {k : Fin d} (hk : 1 < |x k|) :
    x ∉ closure (box (1 : ℝ) (0 : Space d)) := by
  intro hx
  have hc : closure (box (1 : ℝ) (0 : Space d)) ⊆ HigherDimLFPP.DGZ.cbox 0 1 :=
    closure_minimal (HigherDimLFPP.DGZ.obox_subset_cbox _ _) (HigherDimLFPP.DGZ.isClosed_cbox _ _)
  have := hc hx k
  simp only [PiLp.zero_apply, sub_zero] at this
  linarith

theorem mem_buffer_of {d : ℕ} {x : Space d} (hb : ∀ k, |x k| < 6) {k : Fin d} (hk : 1 < |x k|) :
    x ∈ annularBuffer (stdAnnulus d) := by
  refine ⟨fun i => ?_, ?_⟩
  · show |x i - (0 : Space d) i| < 2 * (3 : ℝ)
    simp only [PiLp.zero_apply, sub_zero]
    linarith [hb i]
  · show x ∉ closure (box ((2 : ℝ) / 2) (0 : Space d))
    rw [show (2 : ℝ) / 2 = 1 by norm_num]
    exact not_mem_closure_box_one hk

theorem std_band_subset_buffer (d : ℕ) :
    B_band (s11AnnularInner stdA0 (s11DyadicAnnulus (0 : Fin d → ℚ) 0))
        (s11AnnularOuter stdB0 (s11DyadicAnnulus (0 : Fin d → ℚ) 0)) ⊆
      annularBuffer (stdAnnulus d) := by
  intro x hx
  obtain ⟨hb, k, hk⟩ := mem_unit_band.1 hx
  have h3 : ((stdB0.1 : ℚ) : ℝ) = 3 := by simp [stdB0]
  have h2 : ((stdA0.1 : ℚ) : ℝ) = 2 := by simp [stdA0]
  refine mem_buffer_of (fun i => ?_) (k := k) ?_
  · have := hb i; rw [h3] at this; linarith
  · rw [h2] at hk; linarith

theorem stdM0_mem_buffer {d : ℕ} (hd : 0 < d) :
    ratPt (stdQ0 d) ∈ annularBuffer (stdAnnulus d) := by
  refine mem_buffer_of (fun i => ?_) (k := ⟨0, hd⟩) ?_ <;> rw [ratPt_stdQ0_apply] <;> norm_num

theorem buffer_subset_std_work (d : ℕ) :
    annularBuffer (stdAnnulus d) ⊆
      B_band (s11AnnularInner stdA1 (s11DyadicAnnulus (0 : Fin d → ℚ) 0))
        (s11AnnularOuter stdB1 (s11DyadicAnnulus (0 : Fin d → ℚ) 0)) := by
  rintro x ⟨hout, hin⟩
  refine mem_unit_band.2 ⟨fun k => ?_, ?_⟩
  · have := hout k
    simp only [stdAnnulus, PiLp.zero_apply, sub_zero] at this
    simp only [stdB1]
    push_cast
    linarith
  · by_contra hcon
    simp only [not_exists, not_le, stdA1] at hcon
    apply hin
    apply subset_closure
    intro i
    show |x i - (0 : Space d) i| < (2 : ℝ) / 2
    simp only [PiLp.zero_apply, sub_zero]
    have := hcon i
    push_cast at this
    linarith

/-! ### Scaling between S11's and PR-SV-10's metrics -/

/-- PR-SV-10's (unnormalized) LFPP metric at real cutoff `t`. -/
abbrev s10D (p : Parameters) (t : ℝ) (h : Distribution p.d) : ExtMetric (Space p.d) :=
  s10bFieldMetric p.ξ.1 (i07cField p t h) (continuous_mollify p.ρ (i07cScale t) h)

theorem s10D_le (p : Parameters) (t : ℝ) (h : Distribution p.d) (x y : Space p.d) :
    s10D p t h (x, y) ≤ ENNReal.ofReal (a p (i07cScale t)) *
      contExtMetric (prelimitMetric p (i07cScale t) h) (x, y) := by
  have ha := a_pos p (i07cScale t)
  rw [contExtMetric_apply, ← ENNReal.ofReal_mul ha.le]
  apply le_of_eq
  show ENNReal.ofReal _ = ENNReal.ofReal (a p (i07cScale t) * ((a p (i07cScale t))⁻¹ *
    (HigherDimLQGMetric.fieldLfppMetric p.ξ.1 (mollifiedField p.ρ (i07cScale t) h)).1 (x, y)))
  rw [← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul]
  rfl

/-- A metric dominated by `c` times another: curves transfer, lengths scale by at most `c`. -/
theorem isCurve_len_of_le_mul {α : Type*} {D D' : ExtMetric α} {c : ℝ}
    (hle : ∀ x y, D' (x, y) ≤ ENNReal.ofReal c * D (x, y)) {P : ℝ → α} {a b : ℝ}
    (hP : D.IsCurve P a b) :
    D'.IsCurve P a b ∧ D'.len P a b ≤ ENNReal.ofReal c * D.len P a b := by
  have hf : LipschitzWith (Real.toNNReal c) (fun z : D.Space => D'.pt (D.val z)) := by
    intro z w
    exact hle (D.val z) (D.val w)
  refine ⟨⟨hP.1, hf.continuous.comp_continuousOn hP.2⟩, ?_⟩
  exact (hf.lipschitzOnWith (s := univ)).comp_eVariationOn_le (mapsTo_univ _ _)

/-- S11's arms of the standard template are PR-SV-10's curve arms of the standard annulus, in one
of the two orientations, with lengths scaled by at most `a_s`. -/
theorem std_arm_to_s10 (p : Parameters) (t : ℝ) (h : Distribution p.d) {P : ℝ → Space p.d}
    {u v : ℝ}
    (hP : B_IsArm (contExtMetric (prelimitMetric p (i07cScale t) h))
      (s11AnnularInner stdA0 (s11DyadicAnnulus 0 0)) (s11AnnularOuter stdB0 (s11DyadicAnnulus 0 0))
      P u v) :
    (S10BIsCurveArm (s10D p t h) (annularBuffer (stdAnnulus p.d)) (i07cInner (stdAnnulus p.d))
        (i07cOuter (stdAnnulus p.d)) P u v ∨
      S10BIsCurveArm (s10D p t h) (annularBuffer (stdAnnulus p.d)) (i07cOuter (stdAnnulus p.d))
        (i07cInner (stdAnnulus p.d)) P u v) ∧
    (s10D p t h).len P u v ≤ ENNReal.ofReal (a p (i07cScale t)) *
      (contExtMetric (prelimitMetric p (i07cScale t) h)).len P u v := by
  obtain ⟨hc, hfin, hmaps, hends⟩ := hP
  obtain ⟨hc', hlen⟩ := isCurve_len_of_le_mul (s10D_le p t h) hc
  have hfin' : (s10D p t h).len P u v < ⊤ :=
    lt_of_le_of_lt hlen (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin)
  have hV : MapsTo P (Icc u v) (annularBuffer (stdAnnulus p.d)) :=
    fun s hs => std_band_subset_buffer p.d (hmaps hs)
  rw [std_inner_frontier, std_outer_frontier] at hends
  refine ⟨?_, hlen⟩
  rcases hends with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨hc', hfin', hV, h1, h2⟩
  · exact Or.inr ⟨hc', hfin', hV, h2, h1⟩

/-- On an open set, S11's internal distance is `a_s⁻¹` times PR-SV-10's `weightedDistanceIn`. -/
theorem prelimit_internal_eq_wdi (p : Parameters) (t : ℝ) (h : Distribution p.d)
    {V : Set (Space p.d)} (hV : IsOpen V) (x y : V) :
    (contExtMetric (prelimitMetric p (i07cScale t) h)).internal V (x, y) =
      ENNReal.ofReal (a p (i07cScale t))⁻¹ *
        weightedDistanceIn p.ξ.1 (i07cField p t h) V x y := by
  rw [contExtMetric_internal_eq, prelimitMetric, HigherDimLQGMetric.ContMetric.internal_smul]
  show _ * (HigherDimLQGMetric.fieldLfppMetric p.ξ.1 (mollifiedField p.ρ (i07cScale t) h)).internal
    V x y = _
  rw [← weightedDistanceIn_eq_internal p.ξ.1 _ hV]
  rfl

/-- A finite internal distance below `r` is realized by an actual path in the set. -/
theorem exists_path_of_internal_lt {α : Type*} (D : ExtMetric α) {U : Set α} {x y : U}
    {r : ℝ≥0∞} (h : D.internal U (x, y) < r) :
    ∃ γ : Path (D.pt x) (D.pt y), (∀ u, D.val (γ u) ∈ U) ∧ pathLength γ < r := by
  unfold ExtMetric.internal internalEDist at h
  obtain ⟨⟨γ, hγ⟩, hlt⟩ := iInf_lt_iff.mp h
  refine ⟨γ, fun u => ?_, hlt⟩
  obtain ⟨z, hz, hzγ⟩ := hγ u
  have : D.val (γ u) = z := hzγ.symm
  rw [this]
  exact hz

/-! ### The deterministic translation -/

/-- PR-SV-10's arms of the standard annulus, in either orientation. -/
abbrev StdS10Arm (p : Parameters) (t : ℝ) (h : Distribution p.d) (P : ℝ → Space p.d)
    (u v : ℝ) : Prop :=
  S10BIsCurveArm (s10D p t h) (annularBuffer (stdAnnulus p.d)) (i07cInner (stdAnnulus p.d))
      (i07cOuter (stdAnnulus p.d)) P u v ∨
    S10BIsCurveArm (s10D p t h) (annularBuffer (stdAnnulus p.d)) (i07cOuter (stdAnnulus p.d))
      (i07cInner (stdAnnulus p.d)) P u v

/-- PR-SV-10's constrained distance on the standard buffer. -/
abbrev stdWdi (p : Parameters) (t : ℝ) (h : Distribution p.d) (x y : Space p.d) : ℝ≥0∞ :=
  weightedDistanceIn p.ξ.1 (i07cField p t h) (annularBuffer (stdAnnulus p.d)) x y

/-- A bound `wdi ≤ κ · len_{s10}` on the buffer gives an S11 path in the working set of length
`< κ · len_{S11} + δ`. -/
theorem std_path_of_wdi (p : Parameters) (t : ℝ) (h : Distribution p.d) {x y : Space p.d}
    (hx : x ∈ annularBuffer (stdAnnulus p.d)) (hy : y ∈ annularBuffer (stdAnnulus p.d))
    {κ : ℝ} {L L' : ℝ≥0∞} (hL : L < ⊤)
    (hw : stdWdi p t h x y ≤ ENNReal.ofReal κ * L')
    (hLL : L' ≤ ENNReal.ofReal (a p (i07cScale t)) * L) {δ : ℝ} (hδ : 0 < δ) :
    ∃ γ : Path ((contExtMetric (prelimitMetric p (i07cScale t) h)).pt x)
        ((contExtMetric (prelimitMetric p (i07cScale t) h)).pt y),
      (∀ u, (contExtMetric (prelimitMetric p (i07cScale t) h)).val (γ u) ∈
        B_band (s11AnnularInner stdA1 (s11DyadicAnnulus 0 0))
          (s11AnnularOuter stdB1 (s11DyadicAnnulus 0 0))) ∧
      pathLength γ ≤ ENNReal.ofReal κ * L + ENNReal.ofReal δ := by
  have ha := a_pos p (i07cScale t)
  have hinv : ENNReal.ofReal (a p (i07cScale t))⁻¹ * ENNReal.ofReal (a p (i07cScale t)) = 1 := by
    rw [← ENNReal.ofReal_mul (inv_nonneg.2 ha.le), inv_mul_cancel₀ ha.ne', ENNReal.ofReal_one]
  have hint : (contExtMetric (prelimitMetric p (i07cScale t) h)).internal
      (annularBuffer (stdAnnulus p.d)) (⟨x, hx⟩, ⟨y, hy⟩) ≤ ENNReal.ofReal κ * L := by
    rw [prelimit_internal_eq_wdi p t h (i07c_isOpen_annularBuffer _)]
    calc ENNReal.ofReal (a p (i07cScale t))⁻¹ * stdWdi p t h x y
        ≤ ENNReal.ofReal (a p (i07cScale t))⁻¹ *
            (ENNReal.ofReal κ * (ENNReal.ofReal (a p (i07cScale t)) * L)) := by
          gcongr
          exact hw.trans (by gcongr)
      _ = (ENNReal.ofReal (a p (i07cScale t))⁻¹ * ENNReal.ofReal (a p (i07cScale t))) *
            (ENNReal.ofReal κ * L) := by ring
      _ = ENNReal.ofReal κ * L := by rw [hinv, one_mul]
  have hlt := lt_of_le_of_lt hint (ENNReal.lt_add_right
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hL.ne) (ENNReal.ofReal_pos.2 hδ).ne')
  obtain ⟨γ, hγV, hγlen⟩ := exists_path_of_internal_lt _ hlt
  exact ⟨γ, fun u => buffer_subset_std_work p.d (hγV u), hγlen.le⟩

/-- **The deterministic translation.** At one real cutoff `t` and one field `h`, take PR-SV-10's
crossing (`≥ A`) and attachment (to a point of `S`, coefficient `ε`) clauses for its arms of the
standard annulus, its two-arm estimate (coefficient `C`), and a bound `T` on the distances from `S`
to the menu point. Together they give S11's events on the standard template with constant
`max (ε + T/A) C`. -/
theorem std_events_of_s10 (p : Parameters) (t : ℝ) (h : Distribution p.d)
    {S : Finset (Space p.d)} {A T ε C : ℝ} (hA : 0 < A) (hT : 0 ≤ T) (hε : 0 ≤ ε)
    (harm : ∀ P u v, StdS10Arm p t h P u v →
      ENNReal.ofReal A ≤ (s10D p t h).len P u v ∧
      ∃ x ∈ S, ∃ s ∈ Icc u v,
        stdWdi p t h (P s) x ≤ ENNReal.ofReal ε * (s10D p t h).len P u v)
    (htwo : ∀ P₁ u₁ v₁ P₂ u₂ v₂, StdS10Arm p t h P₁ u₁ v₁ → StdS10Arm p t h P₂ u₂ v₂ →
      ∃ s₁ ∈ Icc u₁ v₁, ∃ s₂ ∈ Icc u₂ v₂, stdWdi p t h (P₁ s₁) (P₂ s₂) ≤
        ENNReal.ofReal C * ((s10D p t h).len P₁ u₁ v₁ + (s10D p t h).len P₂ u₂ v₂))
    (hmenu : ∀ x ∈ S, stdWdi p t h x (ratPt (stdQ0 p.d)) ≤ ENNReal.ofReal T) :
    S11EventsAt p (i07cScale t) h
      (s11AnnularInner stdA0 (s11DyadicAnnulus 0 0)) (s11AnnularOuter stdB0 (s11DyadicAnnulus 0 0))
      (B_band (s11AnnularInner stdA1 (s11DyadicAnnulus 0 0))
        (s11AnnularOuter stdB1 (s11DyadicAnnulus 0 0))) (stdMenu p.d 0 0)
      (Real.toNNReal (max (ε + T / A) C)) := by
  have hφ := continuous_mollify p.ρ (i07cScale t) h
  have hm0 : ratPt (stdQ0 p.d) ∈ annularBuffer (stdAnnulus p.d) :=
    stdM0_mem_buffer (by linarith [p.dimension])
  have hκ : (0 : ℝ) ≤ ε + T / A := by positivity
  have hmax1 : ENNReal.ofReal (ε + T / A) ≤ (Real.toNNReal (max (ε + T / A) C) : ℝ≥0∞) :=
    ENNReal.ofReal_le_ofReal (le_max_left _ _)
  have hmax2 : ENNReal.ofReal C ≤ (Real.toNNReal (max (ε + T / A) C) : ℝ≥0∞) :=
    ENNReal.ofReal_le_ofReal (le_max_right _ _)
  constructor
  · intro P u v hP δ hδ
    obtain ⟨harm', hlen⟩ := std_arm_to_s10 p t h hP
    obtain ⟨hAl, x, hxS, s, hs, hd⟩ := harm P u v harm'
    have hPs : P s ∈ annularBuffer (stdAnnulus p.d) := std_band_subset_buffer p.d (hP.2.2.1 hs)
    have hw : stdWdi p t h (P s) (ratPt (stdQ0 p.d)) ≤
        ENNReal.ofReal (ε + T / A) * (s10D p t h).len P u v := by
      have hTA : ENNReal.ofReal T ≤ ENNReal.ofReal (T / A) * (s10D p t h).len P u v := by
        calc ENNReal.ofReal T = ENNReal.ofReal (T / A) * ENNReal.ofReal A := by
              rw [← ENNReal.ofReal_mul (by positivity), div_mul_cancel₀ _ hA.ne']
          _ ≤ _ := by gcongr
      calc stdWdi p t h (P s) (ratPt (stdQ0 p.d))
          ≤ stdWdi p t h (P s) x + stdWdi p t h x (ratPt (stdQ0 p.d)) :=
            weightedDistanceIn_triangle _ hφ _ _ _ _
        _ ≤ ENNReal.ofReal ε * (s10D p t h).len P u v +
              ENNReal.ofReal (T / A) * (s10D p t h).len P u v :=
            add_le_add hd ((hmenu x hxS).trans hTA)
        _ = ENNReal.ofReal (ε + T / A) * (s10D p t h).len P u v := by
            rw [ENNReal.ofReal_add hε (by positivity), add_mul]
    obtain ⟨γ, hγK, hγlen⟩ := std_path_of_wdi p t h hPs hm0 hP.2.1 hw hlen hδ
    refine ⟨s, hs, stdQ0 p.d, stdQ0_mem p.d, γ, hγK, hγlen.trans ?_⟩
    gcongr
  · intro P R u v u' v' hP hR δ hδ
    obtain ⟨hP', hlenP⟩ := std_arm_to_s10 p t h hP
    obtain ⟨hR', hlenR⟩ := std_arm_to_s10 p t h hR
    obtain ⟨s₁, hs₁, s₂, hs₂, hd⟩ := htwo P u v R u' v' hP' hR'
    have hPs : P s₁ ∈ annularBuffer (stdAnnulus p.d) :=
      std_band_subset_buffer p.d (hP.2.2.1 hs₁)
    have hRs : R s₂ ∈ annularBuffer (stdAnnulus p.d) :=
      std_band_subset_buffer p.d (hR.2.2.1 hs₂)
    have hsum : (s10D p t h).len P u v + (s10D p t h).len R u' v' ≤
        ENNReal.ofReal (a p (i07cScale t)) *
          ((contExtMetric (prelimitMetric p (i07cScale t) h)).len P u v +
            (contExtMetric (prelimitMetric p (i07cScale t) h)).len R u' v') := by
      rw [mul_add]
      exact add_le_add hlenP hlenR
    obtain ⟨γ, hγK, hγlen⟩ := std_path_of_wdi p t h hPs hRs
      (ENNReal.add_lt_top.2 ⟨hP.2.1, hR.2.1⟩) hd hsum hδ
    refine ⟨s₁, hs₁, s₂, hs₂, γ, hγK, hγlen.trans ?_⟩
    gcongr

/-! ### The probabilistic assembly -/

/-- **Tightness of the menu point** (the extra input of the bridge): the constrained distances from
any finite set of the standard buffer to the menu point `(2, …, 2)` are `O(b_t)` with high
probability, uniformly in large `t`, for the source model's fine field below `c`. -/
def StdMenuTight (p : Parameters) (c : Scale) (b : ℝ → ℝ) : Prop :=
  ∀ S : Finset (Space p.d), (↑S : Set (Space p.d)) ⊆ annularBuffer (stdAnnulus p.d) →
    ∀ pp : ℝ, 0 < pp → ∃ T t₁ : ℝ, 0 ≤ T ∧ ∀ t : ℝ, t₁ ≤ t →
      srcP.real {ω | ∃ x ∈ S, ENNReal.ofReal (T * b t) <
        stdWdi p t (srcFineAt p.d c ω) x (ratPt (stdQ0 p.d))} ≤ pp

/-- **A moment form of the menu-point tightness** (the paper's (7.4), SV-07.7, for the point
geometries `(x, (2,…,2); buffer)`, at real cutoffs and in units of `b_t`): one positive moment
order `r`, and for every point `x` of the standard buffer a bound `E[d(x, (2,…,2))^r] ≤ K b_t^r`
for all large real cutoffs. -/
def StdMenuMoment (p : Parameters) (c : Scale) (b : ℝ → ℝ) : Prop :=
  ∃ r : ℝ, 0 < r ∧ ∀ x ∈ annularBuffer (stdAnnulus p.d), ∃ K t₁ : ℝ, ∀ t : ℝ, t₁ ≤ t →
    ∫⁻ ω, stdWdi p t (srcFineAt p.d c ω) x (ratPt (stdQ0 p.d)) ^ r ∂srcP ≤
      ENNReal.ofReal (K * b t ^ r)

/-- The constrained distances of the source model's fine field are measurable. -/
theorem measurable_stdWdi (p : Parameters) (c : Scale) (t : ℝ) (x y : Space p.d) :
    Measurable fun ω => stdWdi p t (srcFineAt p.d c ω) x y :=
  measurable_weightedDistanceIn_of_local_values
    (H := fun z ω => i07cField p t (srcFineAt p.d c ω) z)
    (fun ω => continuous_mollify p.ρ (i07cScale t) (srcFineAt p.d c ω))
    (i07c_isOpen_annularBuffer _)
    (fun z _ => (HigherDimLQGMetric.measurable_distOn_apply
      (mollifierTest p.ρ (i07cScale t) z)).comp
        (S11UnitProp112Small.srcFine_isFine (p := p) c).measurable) p.ξ.1 x y

/-- **Markov:** the moment form gives the menu-point tightness. -/
theorem stdMenuTight_of_moment (p : Parameters) (c : Scale) (b : ℝ → ℝ)
    (hb : ∀ t, 0 ≤ t → 0 < b t) (h : StdMenuMoment p c b) : StdMenuTight p c b := by
  obtain ⟨r, hr, hx⟩ := h
  choose! K t₁ hK using hx
  intro S hS pp hpp
  set Ks : ℝ := ∑ x ∈ S, max (K x) 0 with hKsdef
  have hKs : 0 ≤ Ks := Finset.sum_nonneg fun _ _ => le_max_right _ _
  set T : ℝ := (Ks / pp + 1) ^ r⁻¹ with hTdef
  have hT : 0 < T := Real.rpow_pos_of_pos (by positivity) _
  have hTr : T ^ r = Ks / pp + 1 := by
    rw [hTdef, ← Real.rpow_mul (by positivity), inv_mul_cancel₀ hr.ne', Real.rpow_one]
  refine ⟨T, max 0 (∑ x ∈ S, |t₁ x|), hT.le, fun t ht => ?_⟩
  have ht0 : 0 ≤ t := (le_max_left _ _).trans ht
  have hbt := hb t ht0
  have hbr : 0 < b t ^ r := Real.rpow_pos_of_pos hbt _
  have hone : ∀ x ∈ S, srcP.real {ω | ENNReal.ofReal (T * b t) <
      stdWdi p t (srcFineAt p.d c ω) x (ratPt (stdQ0 p.d))} ≤ max (K x) 0 / T ^ r := by
    intro x hxS
    have htx : t₁ x ≤ t := by
      refine le_trans ?_ ((le_max_right _ _).trans ht)
      exact (le_abs_self _).trans
        (Finset.single_le_sum (f := fun x => |t₁ x|) (fun _ _ => abs_nonneg _) hxS)
    have hmom := hK x (hS hxS) t htx
    have hpos : 0 < (T * b t) ^ r := Real.rpow_pos_of_pos (mul_pos hT hbt) _
    have hsub : {ω | ENNReal.ofReal (T * b t) <
        stdWdi p t (srcFineAt p.d c ω) x (ratPt (stdQ0 p.d))} ⊆
        {ω | ENNReal.ofReal ((T * b t) ^ r) ≤
          stdWdi p t (srcFineAt p.d c ω) x (ratPt (stdQ0 p.d)) ^ r} := by
      intro ω hω
      have hω' : ENNReal.ofReal (T * b t) <
          stdWdi p t (srcFineAt p.d c ω) x (ratPt (stdQ0 p.d)) := hω
      show ENNReal.ofReal ((T * b t) ^ r) ≤
          stdWdi p t (srcFineAt p.d c ω) x (ratPt (stdQ0 p.d)) ^ r
      rw [← ENNReal.ofReal_rpow_of_nonneg (mul_pos hT hbt).le hr.le]
      exact ENNReal.rpow_le_rpow hω'.le hr.le
    have hmk := meas_ge_le_lintegral_div (μ := srcP)
      ((measurable_stdWdi p c t x (ratPt (stdQ0 p.d))).pow_const r).aemeasurable
      (ENNReal.ofReal_pos.2 hpos).ne' ENNReal.ofReal_ne_top
    have hbound : srcP {ω | ENNReal.ofReal (T * b t) <
        stdWdi p t (srcFineAt p.d c ω) x (ratPt (stdQ0 p.d))} ≤
        ENNReal.ofReal (max (K x) 0 / T ^ r) := by
      calc _ ≤ _ := measure_mono hsub
        _ ≤ _ := hmk
        _ ≤ ENNReal.ofReal (max (K x) 0 * b t ^ r) / ENNReal.ofReal ((T * b t) ^ r) :=
            ENNReal.div_le_div_right (hmom.trans (ENNReal.ofReal_le_ofReal
              (mul_le_mul_of_nonneg_right (le_max_left _ _) hbr.le))) _
        _ = _ := by
            rw [← ENNReal.ofReal_div_of_pos hpos, Real.mul_rpow hT.le hbt.le,
              mul_div_mul_right _ _ hbr.ne']
    exact ENNReal.toReal_le_of_le_ofReal (div_nonneg (le_max_right _ _) (by positivity)) hbound
  have hU : {ω | ∃ x ∈ S, ENNReal.ofReal (T * b t) <
      stdWdi p t (srcFineAt p.d c ω) x (ratPt (stdQ0 p.d))} =
      ⋃ x ∈ S, {ω | ENNReal.ofReal (T * b t) <
        stdWdi p t (srcFineAt p.d c ω) x (ratPt (stdQ0 p.d))} := by
    ext ω; simp
  rw [hU]
  calc _ ≤ _ := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ x ∈ S, max (K x) 0 / T ^ r := Finset.sum_le_sum hone
    _ = Ks / T ^ r := by rw [Finset.sum_div]
    _ ≤ pp := by
        rw [hTr, div_le_iff₀ (by positivity), mul_add, mul_div_cancel₀ _ hpp.ne']
        linarith

/-- **Change of units** for the moment form: a moment bound in units `B` gives one in units `b`
once `0 ≤ B_t ≤ K b_t` for large `t` (for (7.4) in `B_n` units, SV-10.8's `B_n ≤ K₁ b_n`). -/
theorem StdMenuMoment.of_units {p : Parameters} {c : Scale} {B b : ℝ → ℝ}
    (h : StdMenuMoment p c B) {K t₂ : ℝ} (hK : 0 ≤ K)
    (hBb : ∀ t, t₂ ≤ t → 0 ≤ B t ∧ B t ≤ K * b t) : StdMenuMoment p c b := by
  obtain ⟨r, hr, hx⟩ := h
  refine ⟨r, hr, fun x hxV => ?_⟩
  obtain ⟨Kx, t₁, hKx⟩ := hx x hxV
  refine ⟨max Kx 0 * K ^ r, max t₁ t₂, fun t ht => ?_⟩
  obtain ⟨hB0, hBK⟩ := hBb t ((le_max_right _ _).trans ht)
  refine (hKx t ((le_max_left _ _).trans ht)).trans (ENNReal.ofReal_le_ofReal ?_)
  have hb0 : 0 ≤ K * b t := hB0.trans hBK
  calc Kx * B t ^ r ≤ max Kx 0 * B t ^ r :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hB0 _)
    _ ≤ max Kx 0 * (K * b t) ^ r :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hB0 hBK hr.le) (le_max_right _ _)
    _ = max Kx 0 * K ^ r * b t ^ r := by
        rcases hK.eq_or_lt with hK0 | hKpos
        · subst hK0
          simp [Real.zero_rpow hr.ne']
        · have hbt : 0 ≤ b t := (mul_nonneg_iff_of_pos_left hKpos).1 hb0
          rw [Real.mul_rpow hK hbt, mul_assoc]

/-- **S11's standard-template input from PR-SV-10's SV-10.16.** `S10BCappedMenuInput` for the
source model's fine field below `γ·1` on the standard annulus, which is the input of
`s10b_local_metric_event_curves_either` and what `s10br_cappedMenu` produces, together with the
menu-point tightness, gives `S11StdProp112FineT p γ`. -/
theorem stdT_of_cappedMenu (p : Parameters) (γ : Scale) (b : ℝ → ℝ)
    (hb : ∀ t, 0 ≤ t → 0 < b t)
    (hcap : S10BCappedMenuInput srcP p.ξ.1
      (fun t ω => i07cField p t (srcFineAt p.d (e24SplitScale γ ⟨1, one_pos⟩) ω))
      (annularBuffer (stdAnnulus p.d)) (i07cInner (stdAnnulus p.d)) (i07cOuter (stdAnnulus p.d))
      b)
    (hmenu : StdMenuTight p (e24SplitScale γ ⟨1, one_pos⟩) b) :
    S11StdProp112FineT p γ := by
  intro qq hqq
  set c := e24SplitScale γ ⟨1, one_pos⟩ with hcdef
  have hmeas : Measurable (srcFineAt p.d c) :=
    (S11UnitProp112Small.srcFine_isFine (p := p) c).measurable
  set pS := min (qq / 2) (1 / 2) with hpSdef
  have hpS0 : 0 < pS := lt_min (by positivity) (by norm_num)
  have hpS1 : pS < 1 := (min_le_right _ _).trans_lt (by norm_num)
  obtain ⟨S, C, Tc, A, t₀, hSV, hC, -, hA, hev⟩ :=
    s10b_local_metric_event_curves_either (μ := srcP) (ξ := p.ξ.1)
      (fun t ω => i07cField p t (srcFineAt p.d c ω))
      (fun t ω => continuous_mollify p.ρ (i07cScale t) (srcFineAt p.d c ω))
      (fun t z => (HigherDimLQGMetric.measurable_distOn_apply
        (mollifierTest p.ρ (i07cScale t) z)).comp hmeas)
      (i07c_isOpen_annularBuffer _)
      (Set.disjoint_left.mpr fun x hx hy => i07c_arm_ends_ne _ hx hy rfl) b hb hcap
      (ε := 1) one_pos hpS0 hpS1
  obtain ⟨T, t₁, hT, hmt⟩ := hmenu S hSV (qq / 2) (by positivity)
  refine ⟨Real.toNNReal (max (1 + T / A) C), max (max t₀ t₁) 0, fun t ht => ?_⟩
  have ht0 : t₀ ≤ t := ((le_max_left _ _).trans (le_max_left _ _)).trans ht
  have ht1 : t₁ ≤ t := ((le_max_right _ _).trans (le_max_left _ _)).trans ht
  have ht2 : 0 ≤ t := (le_max_right _ _).trans ht
  have hbt := hb t ht2
  obtain ⟨E, -, hEm, hEμ, hE⟩ := hev t ht0
  have hsub : {ω | ¬ S11EventsAt p (i07cScale t) (srcFineAt p.d c ω)
      (s11AnnularInner stdA0 (s11DyadicAnnulus 0 0)) (s11AnnularOuter stdB0 (s11DyadicAnnulus 0 0))
      (B_band (s11AnnularInner stdA1 (s11DyadicAnnulus 0 0))
        (s11AnnularOuter stdB1 (s11DyadicAnnulus 0 0))) (stdMenu p.d 0 0)
      (Real.toNNReal (max (1 + T / A) C))} ⊆
      Eᶜ ∪ {ω | ∃ x ∈ S, ENNReal.ofReal (T * b t) <
        stdWdi p t (srcFineAt p.d c ω) x (ratPt (stdQ0 p.d))} := by
    intro ω hω
    by_contra hcon
    simp only [mem_union, mem_compl_iff, not_or, not_not, mem_ofPred_eq, not_exists, not_and,
      not_lt] at hcon
    obtain ⟨G, hGS, -, hboth, htwo⟩ := hE ω hcon.1
    have hev' := std_events_of_s10 p t (srcFineAt p.d c ω) (S := S) (A := A * b t)
      (T := T * b t) (ε := 1) (C := C) (by positivity) (by positivity) zero_le_one
      (fun P u v hP => by
        obtain ⟨hcr, x, hx, s, hs, hd⟩ := hboth P u v hP
        exact ⟨hcr, G.vertex x, hGS x hx, s, hs, hd⟩) htwo (fun x hx => hcon.2 x hx)
    have e : T * b t / (A * b t) = T / A := mul_div_mul_right _ _ hbt.ne'
    rw [e] at hev'
    exact hω hev'
  have hE' : srcP.real Eᶜ ≤ pS := by
    rw [measureReal_compl hEm, probReal_univ]
    have := (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).1 hEμ
    rw [← measureReal_def] at this
    linarith
  calc _ ≤ _ := measureReal_mono hsub
    _ ≤ _ := measureReal_union_le _ _
    _ ≤ pS + qq / 2 := add_le_add hE' (hmt t ht1)
    _ ≤ qq / 2 + qq / 2 := by gcongr; exact min_le_left _ _
    _ = qq := by ring

/-! ### The remaining input in PR-SV-10's terms -/

/-- The unit split scale `1·1`. -/
abbrev stdUnit : Scale := e24SplitScale ⟨1, one_pos⟩ ⟨1, one_pos⟩

theorem stdUnit_eq : stdUnit = (⟨1, zero_lt_one⟩ : Scale) :=
  Subtype.ext (by simp [e24SplitScale])

/-- **What remains of S11's Proposition 11.2 input, in PR-SV-10's terms.** There is a positive
normalizer `b` such that PR-SV-10's capped-menu input (SV-10.14) holds for the source model's fine
field below `1` on the standard annulus, and the menu point is tight at scale `b`. -/
def S11StdCappedInput (p : Parameters) : Prop :=
  ∃ b : ℝ → ℝ, (∀ t, 0 ≤ t → 0 < b t) ∧
    S10BCappedMenuInput srcP p.ξ.1 (fun t ω => i07cField p t (srcFineAt p.d stdUnit ω))
      (annularBuffer (stdAnnulus p.d)) (i07cInner (stdAnnulus p.d)) (i07cOuter (stdAnnulus p.d))
      b ∧
    StdMenuTight p stdUnit b

theorem S11StdCappedInput.stdT {p : Parameters} (h : S11StdCappedInput p) :
    ∃ γ : Scale, S11StdProp112FineT p γ := by
  obtain ⟨b, hb, hcap, hmenu⟩ := h
  exact ⟨⟨1, one_pos⟩, stdT_of_cappedMenu p ⟨1, one_pos⟩ b hb hcap hmenu⟩

/-- **PR-SV-10's hypotheses give the capped-menu half.** With the hypotheses of
`s10br_cappedMenu` (PR-SV-10's SV-10.14 for the actual stationary field) instantiated on the source
model, its fine field below `1` and the standard annulus, only the menu-point tightness remains. -/
theorem s11StdCappedInput_of_s10br (p : Parameters) [NeZero p.d]
    (b : ℝ≥0 → ℝ) (hb : ∀ t, 0 < b t) (hint : S10StationaryIntegerRatios p b)
    (hfrac : S10StationaryFractionalBridge b)
    (Cn : ℕ → ℝ) (hCn : ∀ n, 0 < Cn n)
    (htail : ∀ ρo ρi : ℝ, 0 < ρi → ρi < ρo → S05InverseCrossingTailInput srcP
      (fun n ω => HigherDimLQGMetric.DGZ.acrossDist p.ξ.1 (sourceStationary p.ρ (srcFineAt p.d stdUnit) n ω) 0 ρo ρi)
      Cn)
    {Kb : ℝ} (hKb : 0 < Kb) (hbC : ∀ n : ℕ, b n ≤ Kb * Cn n)
    {Aθ cθ : ℝ → ℕ → ℝ} {a₀ : ℝ} (ha₀ : a₀ < χ p) {L₀ : ℕ} {C c : ℝ}
    {Mdep : ℝ → ℕ → SrcΩ → ℕ} {S : ℕ → ℕ → Set (Space p.d)} {K₁ k₁ J : ℝ} (hC : 0 ≤ C)
    (hc : 0 < c)
    (hres : S08ResidualCommonCoreInput srcP
      (fun t ω => i07cMetric p t (srcFineAt p.d stdUnit ω)) (annularBuffer (stdAnnulus p.d))
      (i07cArmRange p (stdAnnulus p.d))
      (fun t ω => i07cArmLen p (stdAnnulus p.d) t (srcFineAt p.d stdUnit ω)) Aθ cθ a₀ L₀ C c
      Mdep S)
    (hK₁ : 0 ≤ K₁) (hk₁ : 0 < k₁)
    (hA : ∀ θ, 0 ≤ θ → θ < 1 → ∀ n : ℕ, Aθ θ n ≤ K₁ * s10brR b (n + θ))
    (hc₁ : ∀ θ, 0 ≤ θ → θ < 1 → ∀ n : ℕ, k₁ * s10brR b (n + θ) ≤ cθ θ n)
    (hcJ : ∀ θ, 0 ≤ θ → θ < 1 → ∀ n : ℕ, cθ θ n ≤ J * s10brR b (n + θ))
    (hMm : ∀ t L, Measurable (Mdep t L))
    (hMtail : ∀ L : ℕ, L₀ ≤ L → ∃ Cm cm : ℝ, 0 < Cm ∧ 0 < cm ∧ ∀ t : ℝ, 0 ≤ t →
      ∀ m : ℕ, L ≤ m → srcP.real {ω | m < Mdep t L ω} ≤
        Cm * Real.exp (-cm * (m : ℝ) ^ 2 / Real.log (m + 2)))
    (hS : ∀ L M, (S L M).Finite) (hSV : ∀ L M, S L M ⊆ annularBuffer (stdAnnulus p.d))
    (hmenu : StdMenuTight p stdUnit (s10brR b)) :
    S11StdCappedInput p := by
  have hF : IsFineVersion srcP (srcW p.d) (srcKernel p.d) ⟨1, zero_lt_one⟩
      (srcFineAt p.d stdUnit) := by
    have h := S11UnitProp112Small.srcFine_isFine (p := p) stdUnit
    rw [stdUnit_eq] at h ⊢
    exact h
  exact ⟨s10brR b, fun t _ => hb _,
    s10br_cappedMenu p (stdAnnulus p.d) (srcW_spec p.d) (srcKernel p.d) hF b hb hint hfrac Cn
      hCn htail hKb hbC ha₀ hC hc hres hK₁ hk₁ hA hc₁ hcJ hMm hMtail hS hSV, hmenu⟩

/-- `S11StdCappedInput` with the menu-point tightness in moment form ((7.4) of SV-07.7 for the
geometries `(x, (2,…,2); buffer)`, in units of `b_t`). -/
theorem S11StdCappedInput.of_moment {p : Parameters} (b : ℝ → ℝ) (hb : ∀ t, 0 ≤ t → 0 < b t)
    (hcap : S10BCappedMenuInput srcP p.ξ.1 (fun t ω => i07cField p t (srcFineAt p.d stdUnit ω))
      (annularBuffer (stdAnnulus p.d)) (i07cInner (stdAnnulus p.d)) (i07cOuter (stdAnnulus p.d))
      b)
    (hmom : StdMenuMoment p stdUnit b) : S11StdCappedInput p :=
  ⟨b, hb, hcap, stdMenuTight_of_moment p stdUnit b hb hmom⟩

/-- **Route (b) of SV-10.13, in any normalizer.** The capped-menu half of `S11StdCappedInput` from
the hypotheses of `i07c_cappedMenu_of_residual` (§8's residual common core for the LFPP metric of
the source fine field on the standard annulus, the envelope comparisons, the real-cutoff ratio bound,
(8.3), the grid, and the crossing lower tail, all in units of `b`), plus the menu-point moment bound
in the same units. -/
theorem s11StdCappedInput_of_residual (p : Parameters) (b : ℝ → ℝ) (hb : ∀ t, 0 ≤ t → 0 < b t)
    {Aθ cθ : ℝ → ℕ → ℝ} {a₀ : ℝ} {L₀ : ℕ} {C c : ℝ} {Mdep : ℝ → ℕ → SrcΩ → ℕ}
    {S : ℕ → ℕ → Set (Space p.d)} {K₁ k₁ J cη : ℝ} (hC : 0 ≤ C) (hc : 0 < c)
    (hres : S08ResidualCommonCoreInput srcP
      (fun t ω => i07cMetric p t (srcFineAt p.d stdUnit ω)) (annularBuffer (stdAnnulus p.d))
      (i07cArmRange p (stdAnnulus p.d))
      (fun t ω => i07cArmLen p (stdAnnulus p.d) t (srcFineAt p.d stdUnit ω)) Aθ cθ a₀ L₀ C c
      Mdep S)
    (hK₁ : 0 ≤ K₁) (hk₁ : 0 < k₁) (hcη : 0 < cη)
    (hA : ∀ θ, 0 ≤ θ → θ < 1 → ∀ n : ℕ, Aθ θ n ≤ K₁ * b (n + θ))
    (hc₁ : ∀ θ, 0 ≤ θ → θ < 1 → ∀ n : ℕ, k₁ * b (n + θ) ≤ cθ θ n)
    (hcJ : ∀ θ, 0 ≤ θ → θ < 1 → ∀ n : ℕ, cθ θ n ≤ J * b (n + θ))
    (hratio : ∀ s t : ℝ, 0 ≤ s → s ≤ t → cη * pow2 (a₀ * (t - s)) ≤ b s / b t)
    (hMm : ∀ t L, Measurable (Mdep t L))
    (hMtail : ∀ L : ℕ, L₀ ≤ L → ∃ Cm cm : ℝ, 0 < Cm ∧ 0 < cm ∧ ∀ t : ℝ, 0 ≤ t →
      ∀ m : ℕ, L ≤ m → srcP.real {ω | m < Mdep t L ω} ≤
        Cm * Real.exp (-cm * (m : ℝ) ^ 2 / Real.log (m + 2)))
    (hS : ∀ L M, (S L M).Finite) (hSV : ∀ L M, S L M ⊆ annularBuffer (stdAnnulus p.d))
    (hlow : ∀ η : ℝ, 0 < η → ∃ lower : ℝ, 0 < lower ∧ ∀ t : ℝ, 0 ≤ t →
      srcP {ω | crossing p (i07cScale t) (stdAnnulus p.d) (srcFineAt p.d stdUnit ω) <
        ENNReal.ofReal (lower * b t)} ≤ ENNReal.ofReal η)
    (hmom : StdMenuMoment p stdUnit b) :
    S11StdCappedInput p :=
  S11StdCappedInput.of_moment b hb
    (i07c_cappedMenu_of_residual p (stdAnnulus p.d) srcP (srcFineAt p.d stdUnit)
      (S11UnitProp112Small.srcFine_isFine (p := p) stdUnit).measurable b hb hC hc hres hK₁ hk₁
      hcη hA hc₁ hcJ hratio hMm hMtail hS hSV hlow)
    hmom

end PositiveQMetric.S11

#print axioms PositiveQMetric.S11.std_band_subset_buffer
#print axioms PositiveQMetric.S11.stdM0_mem_buffer
#print axioms PositiveQMetric.S11.buffer_subset_std_work
#print axioms PositiveQMetric.S11.s10D_le
#print axioms PositiveQMetric.S11.std_arm_to_s10
#print axioms PositiveQMetric.S11.prelimit_internal_eq_wdi
#print axioms PositiveQMetric.S11.exists_path_of_internal_lt
#print axioms PositiveQMetric.S11.std_path_of_wdi
#print axioms PositiveQMetric.S11.std_events_of_s10
#print axioms PositiveQMetric.S11.stdT_of_cappedMenu
#print axioms PositiveQMetric.S11.S11StdCappedInput.stdT
#print axioms PositiveQMetric.S11.s11StdCappedInput_of_s10br
#print axioms PositiveQMetric.S11.measurable_stdWdi
#print axioms PositiveQMetric.S11.stdMenuTight_of_moment
#print axioms PositiveQMetric.S11.S11StdCappedInput.of_moment
#print axioms PositiveQMetric.S11.s11StdCappedInput_of_residual
#print axioms PositiveQMetric.S11.StdMenuMoment.of_units
