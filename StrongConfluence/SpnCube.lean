import StrongConfluence.SpnSpan

/-!
# The visit spans, part 5: the curves and the sets of the application

`SpanCurve` for quasigeodesics and for (almost) minimizing curves of a weighted metric; the span
bounds for sup-norm cubes `cbox z r`, `obox z r` and for their complements (exterior version); where
the arms of a cubic shell are.
-/

set_option autoImplicit false
open Set Filter Topology PositiveQMetric HigherDimLFPP.DGZ
open LQGMetric.MetricGeometry HigherDimLQGMetric
open scoped ENNReal

namespace StrongConfluence.Spn

section Curves

variable {X : Type*} [TopologicalSpace X] {D : ExtMetric X} {E : X → X → ℝ≥0∞} {P : ℝ → X}
  {L C e : ℝ}

/-- A `C`-quasigeodesic for `E` (with excess `e`), parametrized by `D`-length. `E = D` or `D_U`. -/
theorem spanCurve_of_quasi (hc : D.IsCurve P 0 L) (hcont : ContinuousOn P (Icc 0 L))
    (hlen : ∀ u v, 0 ≤ u → u ≤ v → v ≤ L → D.len P u v = ENNReal.ofReal (v - u))
    (hq : ∀ u v, 0 ≤ u → u ≤ v → v ≤ L →
      D.len P u v ≤ ENNReal.ofReal C * E (P u) (P v) + ENNReal.ofReal e) :
    SpanCurve D E P L 1 C e where
  curve := hc
  cont := hcont
  speed u v hu huv hv := by rw [one_mul, hlen u v hu huv hv]
  quasi u v hu huv hv := by rw [← hlen u v hu huv hv]; exact hq u v hu huv hv

omit [TopologicalSpace X] in
/-- `wD ≤ Λ D` for a length metric `D` and `w ≤ Λ`. -/
lemma weighted_le (hD : D.IsLength) {w : X → ℝ} (hw : Continuous (w ∘ D.val))
    (hpos : ∀ x, 0 < w x) {Λ : ℝ} (hhi : ∀ x, w x ≤ Λ) (x z : X) :
    D.weighted w hw hpos (x, z) ≤ ENNReal.ofReal Λ * D (x, z) := by
  have hΛ : 0 < Λ := (hpos x).trans_le (hhi x)
  have h1 := D.weightedDistOn_mono_weight (w := w) (v := fun _ => Λ) univ (fun x _ => hhi x) (x, z)
  rw [ExtMetric.weighted_apply]
  refine h1.trans (le_of_eq ?_)
  have h2 := D.weightedDistOn_const univ hΛ (⟨x, mem_univ x⟩ : (univ : Set X)) ⟨z, mem_univ z⟩
  rw [D.internal_univ hD x z] at h2
  exact h2

/-- A path of `wD`-excess at most `e`, `λ ≤ w ≤ Λ`, parametrized by `wD`-length, as a `SpanCurve` of
`D`, with speed `1/λ` and constant `Λ`.  `e = 0`: a geodesic of `wD`. -/
theorem spanCurve_of_weighted (hD : D.IsLength) {w : X → ℝ} (hw : Continuous (w ∘ D.val))
    (hpos : ∀ x, 0 < w x) {lo Λ : ℝ} (hlo0 : 0 < lo) (hlo : ∀ x, lo ≤ w x) (hhi : ∀ x, w x ≤ Λ)
    (hc : D.IsCurve P 0 L) (hcont : ContinuousOn P (Icc 0 L))
    (hlen : ∀ u v, 0 ≤ u → u ≤ v → v ≤ L →
      (D.weighted w hw hpos).len P u v = ENNReal.ofReal (v - u))
    (hq : ∀ u v, 0 ≤ u → u ≤ v → v ≤ L →
      ENNReal.ofReal (v - u) ≤ D.weighted w hw hpos (P u, P v) + ENNReal.ofReal e) :
    SpanCurve D (fun x z => D (x, z)) P L (1 / lo) Λ e where
  curve := hc
  cont := hcont
  speed u v hu huv hv := by
    have hsub : Icc u v ⊆ Icc 0 L := Icc_subset_Icc hu hv
    have h1 : ENNReal.ofReal lo * D.len P u v ≤ ENNReal.ofReal (v - u) := by
      rw [← hlen u v hu huv hv, D.len_weighted w hw hpos (hc.2.mono hsub)]
      exact ofReal_mul_curveLength_le_weightedLength huv fun z _ => hlo (P z)
    have h2 : ENNReal.ofReal (1 / lo) * (ENNReal.ofReal lo * D.len P u v) = D.len P u v := by
      rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), one_div_mul_cancel hlo0.ne',
        ENNReal.ofReal_one, one_mul]
    rw [← h2, ENNReal.ofReal_mul (by positivity)]
    exact mul_le_mul' le_rfl h1
  quasi u v hu huv hv := (hq u v hu huv hv).trans
    (add_le_add (weighted_le hD hw hpos hhi _ _) le_rfl)

end Curves

section Cubes

variable {d : ℕ} {D : ExtMetric (Space d)} {E : Space d → Space d → ℝ≥0∞} {P : ℝ → Space d}
  {L A C e κ : ℝ} {z : Space d}

lemma cbox_subset_obox {r R : ℝ} (h : r < R) : cbox z r ⊆ obox z R :=
  fun _ hy i => (hy i).trans_lt h

lemma closure_obox_subset (r : ℝ) : closure (obox z r) ⊆ cbox z r :=
  closure_minimal (obox_subset_cbox z r) (isClosed_cbox z r)

/-- The frontiers of `cbox z r` and `obox z r` lie in the sup-norm sphere of radius `r`. -/
lemma frontier_cbox_subset (r : ℝ) : frontier (cbox z r) ⊆ cbox z r \ obox z r := fun _ hy =>
  ⟨(isClosed_cbox z r).frontier_subset hy,
    fun h => hy.2 (interior_maximal (obox_subset_cbox z r) (isOpen_obox z r) h)⟩

lemma frontier_obox_subset (r : ℝ) : frontier (obox z r) ⊆ cbox z r \ obox z r := fun _ hy =>
  ⟨closure_obox_subset r hy.1, ((isOpen_obox z r).frontier_eq ▸ hy).2⟩

/-- An arm of the cubic shell `(B̄_r, B_R)` has one end on the sphere of radius `r`, the other on the
sphere of radius `R`, stays in the closed shell, and in the open shell between its ends. So a joining
property for all crossings of the shell, in any reading of "crossing", gives `Joined`. -/
theorem IsArm.cube {r R a b : ℝ} (hrR : r < R) (h : IsArm D (cbox z r) (obox z R) P a b) :
    ((P a ∈ cbox z R \ obox z R ∧ P b ∈ cbox z r \ obox z r) ∨
      (P a ∈ cbox z r \ obox z r ∧ P b ∈ cbox z R \ obox z R)) ∧
    MapsTo P (Icc a b) (cbox z R \ obox z r) ∧ MapsTo P (Ioo a b) (obox z R \ cbox z r) := by
  obtain ⟨hab, -, -, -, hends, hin⟩ := h
  have hends' := hends.imp (And.imp (fun h => frontier_obox_subset R h)
    fun h => frontier_cbox_subset r h) (And.imp (fun h => frontier_cbox_subset r h)
    fun h => frontier_obox_subset R h)
  have s1 : cbox z R \ obox z R ⊆ cbox z R \ obox z r := fun y hy =>
    ⟨hy.1, fun h => hy.2 fun i => (h i).trans hrR⟩
  have s2 : cbox z r \ obox z r ⊆ cbox z R \ obox z r := fun y hy =>
    ⟨fun i => (hy.1 i).trans hrR.le, hy.2⟩
  refine ⟨hends', fun t ht => ?_, hin⟩
  rcases ht.1.eq_or_lt with rfl | h1
  · exact hends'.elim (fun h => s1 h.1) fun h => s2 h.1
  rcases ht.2.eq_or_lt with rfl | h2
  · exact hends'.elim (fun h => s2 h.2) fun h => s1 h.2
  · have := hin t ⟨h1, h2⟩
    exact ⟨obox_subset_cbox z R this.1, fun h => this.2 (obox_subset_cbox z r h)⟩

/-- The arms of the exterior version are the arms of the same shell. -/
theorem isArm_compl_iff {r R a b : ℝ} :
    IsArm D (obox z R)ᶜ (cbox z r)ᶜ P a b ↔ IsArm D (cbox z r) (obox z R) P a b := by
  have hset : ∀ x, x ∈ (cbox z r)ᶜ \ (obox z R)ᶜ ↔ x ∈ obox z R \ cbox z r := fun x => by
    rw [Set.mem_sdiff, Set.mem_sdiff, mem_compl_iff, mem_compl_iff, not_not]; exact and_comm
  simp only [IsArm, frontier_compl, hset]
  rw [or_comm]

theorem joined_compl_iff {r R y : ℝ} :
    Joined D E (obox z R)ᶜ (cbox z r)ᶜ κ y ↔ Joined D E (cbox z r) (obox z R) κ y := by
  simp only [Joined, isArm_compl_iff]

/-- **The span bound for cubes**: radii `a 0 < a 1 < ...`, both ends of the curve outside `B_{a j}`, `j ≥ 1`. -/
theorem span_bound_cube (hP : SpanCurve D E P L A C e) (hA : 0 ≤ A) (hC : 0 ≤ C) (he : 0 ≤ e)
    (hκ : 0 ≤ κ) {a y : ℕ → ℝ} (ha : ∀ j, a j < a (j + 1)) (hy : ∀ j, 0 ≤ y j)
    (hJ : ∀ j, Joined D E (cbox z (a j)) (obox z (a (j + 1))) κ (y j))
    (h0 : ∀ j, P 0 ∉ obox z (a (j + 1))) (hL : ∀ j, P L ∉ obox z (a (j + 1)))
    (hsum : Summable fun j => factor (C * κ * A) ^ j * y j) :
    S15.visitSpan P L (cbox z (a 0)) ≤
      C * (1 - factor (C * κ * A)) * ∑' j, factor (C * κ * A) ^ j * y j + e :=
  span_bound hP hA hC he hκ hy hJ (fun _ => isClosed_cbox z _) (fun _ => isOpen_obox z _)
    (fun j => cbox_subset_obox (ha j)) (fun _ => obox_subset_cbox z _) h0 hL hsum

/-- **The exterior version of the span bound**: radii `a 0 > a 1 > ...`, both ends of the
curve in `B̄_{a j}`, `j ≥ 1`; the span of the closed exterior of `B_{a 0}`. -/
theorem span_bound_exterior (hP : SpanCurve D E P L A C e) (hA : 0 ≤ A) (hC : 0 ≤ C) (he : 0 ≤ e)
    (hκ : 0 ≤ κ) {a y : ℕ → ℝ} (ha : ∀ j, a (j + 1) < a j) (hy : ∀ j, 0 ≤ y j)
    (hJ : ∀ j, Joined D E (cbox z (a (j + 1))) (obox z (a j)) κ (y j))
    (h0 : ∀ j, P 0 ∈ cbox z (a (j + 1))) (hL : ∀ j, P L ∈ cbox z (a (j + 1)))
    (hsum : Summable fun j => factor (C * κ * A) ^ j * y j) :
    S15.visitSpan P L (obox z (a 0))ᶜ ≤
      C * (1 - factor (C * κ * A)) * ∑' j, factor (C * κ * A) ^ j * y j + e :=
  span_bound (K := fun j => (obox z (a j))ᶜ) (O := fun j => (cbox z (a (j + 1)))ᶜ) hP hA hC he hκ hy
    (fun j => joined_compl_iff.2 (hJ j)) (fun _ => (isOpen_obox z _).isClosed_compl)
    (fun _ => (isClosed_cbox z _).isOpen_compl)
    (fun j => compl_subset_compl.2 (cbox_subset_obox (ha j)))
    (fun _ => compl_subset_compl.2 (obox_subset_cbox z _)) (fun j => not_not.2 (h0 j))
    (fun j => not_not.2 (hL j)) hsum

end Cubes

end StrongConfluence.Spn
