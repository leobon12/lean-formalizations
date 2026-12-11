import PositiveQMetric.S20.S20CoreDefs
import PositiveQMetric.S18.AssemblySelector

/-!
# S20c-BallMarks (2/3): the mark relation of one slot

Paper: Lemma 13.39's proof, text 4749–4750 and 4770–4772; the mark test (13.13); Lemma 12.6.

For a slot (template transported to a catalog scale: points `Q₁, Q₂`, centre `C`, radii
`ρ₁ < ρ₂`, buffer `K = s21Ann C (ρ₁/2) (2ρ₂)`), `S20cbRel` is the Borel relation between fields
and **mark codes** `(γ, u, v, α) ∈ C([0,1], ℝ^d) × ℝ × ℝ × ℝ`:
* `γ` is a constant-speed canonical geodesic of the buffer from `Q₁` to `Q₂`, with speed the
  canonical buffer internal distance (`S18ConstrainedGeodesicRel`, Borel by Lemma A.9);
* that speed is `< c₀ α`, and `0 < u < v < 1`, `0 < α`;
* `γ u, γ v` lie in the closed annulus and the competitor passes S21's field-local lower tests at
  `(γ u, γ v)` at a rational threshold `> α` (an open condition, by A.2 jointly in the metric:
  `s20cb_isOpen_lowerTests`).

Proved here:
* `s20cb_measurableSet_rel`: the relation is Borel (Borel rules);
* `s20cb_injOn_of_geodesic`: such a geodesic is injective (a loop would shortcut the buffer
  internal distance), so no Lemma 12.6 arc is needed;
* `s20cb_speed_transfer`, `s20cb_tests_transfer`: speed bounds of curves in `V` and the local
  tests transfer between metrics with the same internal distances on `V`;
* `s20cb_isMark_of_rel`: an admissible code of `g'` is a protected mark (`S20cIsMark`) for every
  `g` whose two metrics have the same internal distances as those of `g'` on `V ⊇ K`, when the
  competitor of `g` is a length metric with ambient-continuous points;
* `s20cb_rel_nonempty`: every outcome of the transported template (`S21LocalTemplate`, ratio
  `c'' < c₀`) has an admissible code (constrained attainment `exists_constrained_code`, and
  lower semicontinuity of the competitor tests near the template points).

See `planning/reports/S20c-BallMarks.md`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal
open LQGMetric.MetricGeometry

namespace PositiveQMetric

open Assembly Interfaces HigherDimLQGMetric

variable {p : Parameters}

local instance s20cbLSCSC (d : ℕ) : SecondCountableTopology (LSCMetric (Space d)) :=
  TopologicalSpace.secondCountableTopology_induced _ _ _
local instance s20cbMS (d : ℕ) : MeasurableSpace C(unitInterval, Space d) := borel _
local instance s20cbBS (d : ℕ) : BorelSpace C(unitInterval, Space d) := ⟨rfl⟩
local instance s20cbPS (d : ℕ) : PolishSpace C(unitInterval, Space d) :=
  LQGMetric.polishSpace_continuousMap _ _

/-- The internal distance of an `LSCMetric` in a set, for arbitrary endpoints, is the tested
internal distance of A.2. -/
theorem s20cb_internalEDist_eq_tested {d : ℕ} (D : LSCMetric (Space d)) (U : Set (Space d))
    (x y : Space d) :
    internalEDist (D.toExtMetric.pt '' U) (D.toExtMetric.pt x) (D.toExtMetric.pt y) =
      Appendix.testedInternalDistance (lscEMetric D) U x y := by
  unfold Appendix.testedInternalDistance
  have hset : (D.toExtMetric.pt '' U : Set D.toExtMetric.Space) =
      (Appendix.ambientPoint ⁻¹' U : Set (Appendix.TestedMetricSpace (lscEMetric D))) :=
    Set.image_id U
  rw [hset]
  rfl

/-- **A.2, jointly in the metric**: compactly constrained internal distances are jointly lower
semicontinuous in the `LSCMetric` and the two endpoints. -/
theorem s20cb_lsc_internal {d : ℕ} {W : Set (Space d)} (hW : IsCompact W) :
    LowerSemicontinuous (fun q : LSCMetric (Space d) × (Space d × Space d) =>
      internalEDist (q.1.toExtMetric.pt '' W) (q.1.toExtMetric.pt q.2.1)
        (q.1.toExtMetric.pt q.2.2)) := by
  have hm : LowerSemicontinuous (fun q : LSCMetric (Space d) × (Space d × Space d) =>
      Appendix.testedDistance (lscEMetric q.1) q.2.1 q.2.2) :=
    (s18_lowerSemicontinuous_eval d).comp continuous_id
  have h := Appendix.lemmaA2_compact_internal_lsc (S := LSCMetric (Space d))
    (fun M => lscEMetric M) hm hW
  have heq : (fun q : LSCMetric (Space d) × (Space d × Space d) =>
      internalEDist (q.1.toExtMetric.pt '' W) (q.1.toExtMetric.pt q.2.1)
        (q.1.toExtMetric.pt q.2.2)) = fun q =>
      Appendix.testedInternalDistance (lscEMetric q.1) W q.2.1 q.2.2 := by
    funext q
    exact s20cb_internalEDist_eq_tested q.1 W q.2.1 q.2.2
  rw [heq]
  exact h

/-- The field-local lower tests of S21 at a fixed threshold form an open set of
(metric, endpoint, endpoint). -/
theorem s20cb_isOpen_lowerTests {d : ℕ} (C : Space d) (β ρ₁ ρ₂ : ℝ) :
    IsOpen {q : LSCMetric (Space d) × (Space d × Space d) |
      S21LocalLowerTests q.1.toExtMetric q.2.1 q.2.2 C β ρ₁ ρ₂} := by
  have hB := s20cb_lsc_internal (s21Ann_isCompact C ρ₁ ρ₂)
  have hK := s20cb_lsc_internal (s21Ann_isCompact C (ρ₁ / 2) (2 * ρ₂))
  have h1 : IsOpen {q : LSCMetric (Space d) × (Space d × Space d) |
      ENNReal.ofReal β < internalEDist (q.1.toExtMetric.pt '' s21Ann C ρ₁ ρ₂)
        (q.1.toExtMetric.pt q.2.1) (q.1.toExtMetric.pt q.2.2)} :=
    hB.isOpen_preimage _
  -- the strip tests, jointly in the strip point
  set P : (LSCMetric (Space d) × (Space d × Space d)) → Space d → Prop := fun q σ =>
    ENNReal.ofReal β < internalEDist (q.1.toExtMetric.pt '' s21Ann C (ρ₁ / 2) (2 * ρ₂))
        (q.1.toExtMetric.pt q.2.1) (q.1.toExtMetric.pt σ) ∧
      ENNReal.ofReal β < internalEDist (q.1.toExtMetric.pt '' s21Ann C (ρ₁ / 2) (2 * ρ₂))
        (q.1.toExtMetric.pt q.2.2) (q.1.toExtMetric.pt σ) with hP
  have hPo : IsOpen {z : (LSCMetric (Space d) × (Space d × Space d)) × Space d | P z.1 z.2} := by
    have c1 : Continuous fun z : (LSCMetric (Space d) × (Space d × Space d)) × Space d =>
        (z.1.1, (z.1.2.1, z.2)) :=
      (continuous_fst.comp continuous_fst).prodMk
        ((continuous_fst.comp (continuous_snd.comp continuous_fst)).prodMk continuous_snd)
    have c2 : Continuous fun z : (LSCMetric (Space d) × (Space d × Space d)) × Space d =>
        (z.1.1, (z.1.2.2, z.2)) :=
      (continuous_fst.comp continuous_fst).prodMk
        ((continuous_snd.comp (continuous_snd.comp continuous_fst)).prodMk continuous_snd)
    exact ((hK.comp c1).isOpen_preimage _).inter ((hK.comp c2).isOpen_preimage _)
  have hStr : IsCompact (s21Strips C ρ₁ ρ₂) := by
    have hf : Continuous (fun x : Space d => cubicalRadius (x - C)) :=
      continuous_cubicalRadius.comp (continuous_id.sub continuous_const)
    apply Metric.isCompact_of_isClosed_isBounded
    · exact (isClosed_eq hf continuous_const).union (isClosed_eq hf continuous_const)
    · rw [Metric.isBounded_iff_subset_closedBall C]
      refine ⟨Real.sqrt d * max |ρ₁| |ρ₂|, fun x hx => ?_⟩
      rw [Metric.mem_closedBall, dist_eq_norm]
      refine (norm_le_sqrt_mul_cubicalRadius _).trans
        (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
      rcases hx with h | h
      · rw [h]; exact (le_abs_self _).trans (le_max_left _ _)
      · rw [h]; exact (le_abs_self _).trans (le_max_right _ _)
  have h2 : IsOpen {q : LSCMetric (Space d) × (Space d × Space d) |
      ∀ σ ∈ s21Strips C ρ₁ ρ₂, P q σ} := by
    rw [isOpen_iff_mem_nhds]
    intro q₀ hq₀
    exact hStr.eventually_forall_of_forall_eventually fun σ hσ =>
      hPo.mem_nhds (show P (q₀, σ).1 (q₀, σ).2 from hq₀ σ hσ)
  exact h1.inter h2

/-- The extension of a code curve to `ℝ`. -/
abbrev s20cbCurve {d : ℕ} (γ : C(unitInterval, Space d)) : ℝ → Space d :=
  ContinuousMap.IccExtendCM γ

theorem s20cb_continuous_eval {d : ℕ} :
    Continuous (fun x : C(unitInterval, Space d) × ℝ => s20cbCurve x.1 x.2) :=
  continuous_eval.comp ((ContinuousMap.IccExtendCM).continuous.prodMap continuous_id)

/-- The geodesic speed of a slot: the canonical internal distance of the two template points in
the buffer. -/
def s20cbSpeed (E : Rule p) (Q₁ Q₂ C : Space p.d) (ρ₁ ρ₂ : ℝ) (g : Distribution p.d) : ℝ≥0 :=
  (internalEDist ((E g).toExtMetric.pt '' s21Ann C (ρ₁ / 2) (2 * ρ₂))
    ((E g).toExtMetric.pt Q₁) ((E g).toExtMetric.pt Q₂)).toNNReal

theorem s20cb_measurable_speed {E : Rule p} (hE : BorelRule E) (Q₁ Q₂ C : Space p.d)
    (ρ₁ ρ₂ : ℝ) : Measurable (s20cbSpeed E Q₁ Q₂ C ρ₁ ρ₂) := by
  have h := (s20cb_lsc_internal (d := p.d) (s21Ann_isCompact C (ρ₁ / 2) (2 * ρ₂))).measurable
  exact ENNReal.measurable_toNNReal.comp
    (h.comp ((s18_measurable_rule hE).prodMk
      (measurable_const (a := ((Q₁, Q₂) : Space p.d × Space p.d)))))

/-- **The mark relation of a slot.** A code `(γ, u, v, α)` is admissible for the field `g` when
`γ` is a constant-speed canonical geodesic in the buffer from `Q₁` to `Q₂` (speed the buffer
internal distance, `S18ConstrainedGeodesicRel`), the speed is `< c₀ α`, the protected times
satisfy `0 < u < v < 1`, `γ u, γ v` lie in the closed annulus, and the competitor passes the
field-local lower tests at `(γ u, γ v)` at a rational threshold `> α`. -/
def S20cbRel (E D : Rule p) (Q₁ Q₂ C : Space p.d) (ρ₁ ρ₂ c₀ : ℝ) :
    Set (Distribution p.d × (C(unitInterval, Space p.d) × ℝ × ℝ × ℝ)) :=
  {x | 0 < x.2.2.1 ∧ x.2.2.1 < x.2.2.2.1 ∧ x.2.2.2.1 < 1 ∧ 0 < x.2.2.2.2 ∧
    (x.1, x.2.1) ∈ S18ConstrainedGeodesicRel E Q₁ Q₂ (s21Ann C (ρ₁ / 2) (2 * ρ₂))
      (s20cbSpeed E Q₁ Q₂ C ρ₁ ρ₂) ∧
    (s20cbSpeed E Q₁ Q₂ C ρ₁ ρ₂ x.1 : ℝ) < c₀ * x.2.2.2.2 ∧
    s20cbCurve x.2.1 x.2.2.1 ∈ s21Ann C ρ₁ ρ₂ ∧ s20cbCurve x.2.1 x.2.2.2.1 ∈ s21Ann C ρ₁ ρ₂ ∧
    ∃ β : ℚ, x.2.2.2.2 < β ∧ S21LocalLowerTests (D x.1).toExtMetric (s20cbCurve x.2.1 x.2.2.1)
      (s20cbCurve x.2.1 x.2.2.2.1) C β ρ₁ ρ₂}

theorem s20cb_measurableSet_rel {E D : Rule p} (hE : BorelRule E) (hD : BorelRule D)
    (Q₁ Q₂ C : Space p.d) (ρ₁ ρ₂ c₀ : ℝ) : MeasurableSet (S20cbRel E D Q₁ Q₂ C ρ₁ ρ₂ c₀) := by
  set Z := Distribution p.d × (C(unitInterval, Space p.d) × ℝ × ℝ × ℝ)
  have hu : Measurable fun x : Z => x.2.2.1 := measurable_fst.comp (measurable_snd.comp measurable_snd)
  have hv : Measurable fun x : Z => x.2.2.2.1 :=
    measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))
  have hα : Measurable fun x : Z => x.2.2.2.2 :=
    measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))
  have hγ : Measurable fun x : Z => x.2.1 := measurable_fst.comp measurable_snd
  have hcu : Measurable fun x : Z => s20cbCurve x.2.1 x.2.2.1 :=
    s20cb_continuous_eval.measurable.comp (hγ.prodMk hu)
  have hcv : Measurable fun x : Z => s20cbCurve x.2.1 x.2.2.2.1 :=
    s20cb_continuous_eval.measurable.comp (hγ.prodMk hv)
  have hL : Measurable fun x : Z => (s20cbSpeed E Q₁ Q₂ C ρ₁ ρ₂ x.1 : ℝ) :=
    (s20cb_measurable_speed hE Q₁ Q₂ C ρ₁ ρ₂).coe_nnreal_real.comp measurable_fst
  have hgeo : MeasurableSet {x : Z | (x.1, x.2.1) ∈ S18ConstrainedGeodesicRel E Q₁ Q₂
      (s21Ann C (ρ₁ / 2) (2 * ρ₂)) (s20cbSpeed E Q₁ Q₂ C ρ₁ ρ₂)} :=
    (s18_measurableSet_constrainedGeodesic E Q₁ Q₂
      (s21Ann_isCompact C (ρ₁ / 2) (2 * ρ₂)).isClosed _ (s18_measurable_eval_rule hE)
      (s20cb_measurable_speed hE Q₁ Q₂ C ρ₁ ρ₂)).preimage (measurable_fst.prodMk hγ)
  have hB : MeasurableSet (s21Ann C ρ₁ ρ₂) := (s21Ann_isCompact C ρ₁ ρ₂).isClosed.measurableSet
  have htest : MeasurableSet {x : Z | ∃ β : ℚ, x.2.2.2.2 < β ∧
      S21LocalLowerTests (D x.1).toExtMetric (s20cbCurve x.2.1 x.2.2.1)
        (s20cbCurve x.2.1 x.2.2.2.1) C β ρ₁ ρ₂} := by
    simp only [ofPred_exists]
    refine MeasurableSet.iUnion fun β => ?_
    refine (measurableSet_lt hα measurable_const).inter ?_
    exact (s20cb_isOpen_lowerTests C β ρ₁ ρ₂).measurableSet.preimage
      (((s18_measurable_rule hD).comp measurable_fst).prodMk (hcu.prodMk hcv))
  exact (measurableSet_lt measurable_const hu).inter ((measurableSet_lt hu hv).inter
    ((measurableSet_lt hv measurable_const).inter ((measurableSet_lt measurable_const hα).inter
      (hgeo.inter ((measurableSet_lt hL (hα.const_mul c₀)).inter
        ((hB.preimage hcu).inter ((hB.preimage hcv).inter htest)))))))


/-! ### Deterministic facts about speed-bounded curves -/

section Det

variable {d : ℕ}

theorem s20cb_speed_mono {A : ExtMetric (Space d)} {P : ℝ → Space d} {L : ℝ≥0} {s t : ℝ}
    (h : Appendix.MetricSpeedBound (fun x y => A (x, y)) P L 0 1) (hs : 0 ≤ s) (ht : t ≤ 1) :
    Appendix.MetricSpeedBound (fun x y => A (x, y)) P L s t :=
  fun x hx y hy => h x ⟨hs.trans hx.1, hx.2.trans ht⟩ y ⟨hs.trans hy.1, hy.2.trans ht⟩

theorem s20cb_lipschitz_of_speed {A : ExtMetric (Space d)} {P : ℝ → Space d} {L : ℝ≥0}
    {s t : ℝ} (h : Appendix.MetricSpeedBound (fun x y => A (x, y)) P L s t) :
    LipschitzOnWith L (A.pt ∘ P) (Icc s t) := by
  intro x hx y hy
  calc edist ((A.pt ∘ P) x) ((A.pt ∘ P) y) = A (P x, P y) := rfl
    _ ≤ ENNReal.ofReal (L * dist x y) := h x hx y hy
    _ = (L : ℝ≥0∞) * edist x y := by
        rw [edist_dist, ENNReal.ofReal_mul (NNReal.coe_nonneg L), ENNReal.ofReal_coe_nnreal]

theorem s20cb_isCurve_of_speed {A : ExtMetric (Space d)} {P : ℝ → Space d} {L : ℝ≥0} {s t : ℝ}
    (hst : s ≤ t) (h : Appendix.MetricSpeedBound (fun x y => A (x, y)) P L s t) :
    A.IsCurve P s t :=
  ⟨hst, (s20cb_lipschitz_of_speed h).continuousOn⟩

theorem s20cb_len_le_of_speed {A : ExtMetric (Space d)} {P : ℝ → Space d} {L : ℝ≥0} {s t : ℝ}
    (h : Appendix.MetricSpeedBound (fun x y => A (x, y)) P L s t) :
    A.len P s t ≤ ENNReal.ofReal (L * (t - s)) := by
  rw [S14.len_eq_curveLengthWith]
  exact h.curveLength_le

/-- A constant-speed curve whose speed is the internal distance of its endpoints in a set
containing it is injective. -/
theorem s20cb_injOn_of_geodesic {A : ExtMetric (Space d)} {K : Set (Space d)} {P : ℝ → Space d}
    {L : ℝ≥0} (hL : 0 < L)
    (hLeq : (L : ℝ≥0∞) = internalEDist (A.pt '' K) (A.pt (P 0)) (A.pt (P 1)))
    (hK : MapsTo P (Icc 0 1) K)
    (h : Appendix.MetricSpeedBound (fun x y => A (x, y)) P L 0 1) : InjOn P (Icc 0 1) := by
  have key : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, s < t → P s ≠ P t := by
    intro s hs t ht hst heq
    have hI : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 →
        internalEDist (A.pt '' K) (A.pt (P a)) (A.pt (P b)) ≤ ENNReal.ofReal (L * (b - a)) := by
      intro a b ha hab hb
      have hsp := s20cb_speed_mono h ha hb
      have hc := (s20cb_isCurve_of_speed hab hsp).2
      have hmaps : MapsTo (A.pt ∘ P) (Icc a b) (A.pt '' K) := fun τ hτ =>
        ⟨P τ, hK ⟨ha.trans hτ.1, hτ.2.trans hb⟩, rfl⟩
      exact (internalEDist_le_curveLength hab hc hmaps).trans (s20cb_len_le_of_speed hsp)
    have h1 := hI 0 s le_rfl hs.1 hs.2
    have h2 := hI t 1 ht.1 ht.2 le_rfl
    have htri := internalEDist_triangle (A.pt '' K) (A.pt (P 0)) (A.pt (P s)) (A.pt (P 1))
    rw [heq] at h1 htri
    have hsum : internalEDist (A.pt '' K) (A.pt (P 0)) (A.pt (P 1)) ≤
        ENNReal.ofReal (L * (s - 0) + L * (1 - t)) := by
      rw [ENNReal.ofReal_add (mul_nonneg (NNReal.coe_nonneg L) (by linarith [hs.1]))
        (mul_nonneg (NNReal.coe_nonneg L) (by linarith [ht.2]))]
      exact htri.trans (add_le_add h1 h2)
    rw [← hLeq] at hsum
    have hlt : ENNReal.ofReal (L * (s - 0) + L * (1 - t)) < (L : ℝ≥0∞) := by
      rw [← ENNReal.ofReal_coe_nnreal]
      apply (ENNReal.ofReal_lt_ofReal_iff (by exact_mod_cast hL)).mpr
      have hL' : (0 : ℝ) < L := by exact_mod_cast hL
      nlinarith
    exact absurd (hsum.trans_lt hlt) (lt_irrefl _)
  intro s hs t ht heq
  rcases lt_trichotomy s t with hst | hst | hst
  · exact absurd heq (key s hs t ht hst)
  · exact hst
  · exact absurd heq.symm (key t ht s hs hst)

/-- A speed bound of a curve in `V` transfers to a metric with the same internal distances on
`V`. -/
theorem s20cb_speed_transfer {A A' : ExtMetric (Space d)} {V : Set (Space d)}
    (hAA' : E24SameInternal A A' V) {P : ℝ → Space d} {L : ℝ≥0} (hV : MapsTo P (Icc 0 1) V)
    (h : Appendix.MetricSpeedBound (fun x y => A (x, y)) P L 0 1) :
    Appendix.MetricSpeedBound (fun x y => A' (x, y)) P L 0 1 := by
  have key : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, s ≤ t →
      A' (P s, P t) ≤ ENNReal.ofReal (L * dist s t) := by
    intro s hs t ht hst
    have hsp := s20cb_speed_mono h hs.1 ht.2
    have h1 := e24_dist_le_curveLength hAA' hst (s20cb_isCurve_of_speed hst hsp).2
      (hV.mono_left (Icc_subset_Icc hs.1 ht.2))
    have h2 := s20cb_len_le_of_speed hsp
    rw [Real.dist_eq, abs_of_nonpos (by linarith), neg_sub]
    exact h1.trans h2
  intro s hs t ht
  rcases le_total s t with hst | hst
  · exact key s hs t ht hst
  · show A' (P s, P t) ≤ _
    rw [A'.comm, dist_comm]
    exact key t ht s hs hst

/-- The field-local lower tests transfer to a metric with the same internal distances on a set
containing the buffer. -/
theorem s20cb_tests_transfer {A A' : ExtMetric (Space d)} {V : Set (Space d)}
    (hAA' : E24SameInternal A A' V) {x y C : Space d} {β ρ₁ ρ₂ : ℝ} (hρ : 0 < ρ₁)
    (hKV : s21Ann C (ρ₁ / 2) (2 * ρ₂) ⊆ V) (hT : S21LocalLowerTests A x y C β ρ₁ ρ₂) :
    S21LocalLowerTests A' x y C β ρ₁ ρ₂ := by
  have hBV : s21Ann C ρ₁ ρ₂ ⊆ V := (s21Ann_subset_buffer C hρ).trans hKV
  obtain ⟨h1, h2⟩ := hT
  refine ⟨?_, fun σ hσ => ?_⟩
  · rw [e24_internal_eq_of_sameInternal hBV hAA']
    exact h1
  · rw [e24_internal_eq_of_sameInternal hKV hAA', e24_internal_eq_of_sameInternal hKV hAA']
    exact h2 σ hσ

/-- The field-local lower tests imply the global lower bound (S21's exit argument). -/
theorem s20cb_global_lower (D : ExtMetric (Space d)) (hD : D.IsLength)
    (hval : Continuous D.val) {x y C : Space d} {β ρ₁ ρ₂ : ℝ} (hρ : 0 < ρ₁)
    (hx : x ∈ s21Ann C ρ₁ ρ₂) (hT : S21LocalLowerTests D x y C β ρ₁ ρ₂) :
    ENNReal.ofReal β ≤ D (x, y) := by
  obtain ⟨hconf, hstrip⟩ := hT
  apply s21_local_tests_imply_global_lower D hD (B := s21Ann C ρ₁ ρ₂)
    (O := s21Ann C (ρ₁ / 2) (2 * ρ₂)) (S := s21Strips C ρ₁ ρ₂) _ hconf.le
    (fun σ hσ => (hstrip σ hσ).1.le)
  intro P s' t' hP hPs hleave
  have hPc : ContinuousOn P (Icc s' t') := hval.comp_continuousOn hP.2
  obtain ⟨σ, hσ, hσS, hmaps⟩ := s21_annulus_exit P hPc (hPs ▸ hx) hleave
  exact ⟨σ, hσ, hσS, hmaps.mono_right (s21Ann_subset_buffer C hρ)⟩

end Det

theorem s20cb_curve_mem {d : ℕ} (γ : C(unitInterval, Space d)) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    s20cbCurve γ t = γ ⟨t, ht⟩ :=
  ContinuousMap.IccExtendCM_of_mem ht

/-- **Validity by transfer.** An admissible code of a field `g'` is a protected mark (`S20cIsMark`)
for every field `g` whose canonical and competitor metrics have the same internal distances as
those of `g'` on a set `V` containing the buffer, provided the competitor of `g` is a length
metric with ambient-continuous points. -/
theorem s20cb_isMark_of_rel {E D : Rule p} {Q₁ Q₂ C : Space p.d} {ρ₁ ρ₂ c₀ : ℝ} (hρ : 0 < ρ₁)
    {Ω V : Set (Space p.d)} (hKΩ : s21Ann C (ρ₁ / 2) (2 * ρ₂) ⊆ Ω)
    (hKV : s21Ann C (ρ₁ / 2) (2 * ρ₂) ⊆ V) {g g' : Distribution p.d}
    {τ : C(unitInterval, Space p.d) × ℝ × ℝ × ℝ} (hτ : (g', τ) ∈ S20cbRel E D Q₁ Q₂ C ρ₁ ρ₂ c₀)
    (hE : E24SameInternal (E g').toExtMetric (E g).toExtMetric V)
    (hD : E24SameInternal (D g').toExtMetric (D g).toExtMetric V)
    (hlen : (D g).toExtMetric.IsLength) (hval : Continuous (D g).toExtMetric.val) :
    S20cIsMark (E g).toExtMetric (D g).toExtMetric c₀ Ω (s20cbCurve τ.1) τ.2.1 τ.2.2.1 τ.2.2.2 := by
  obtain ⟨γ, u, v, α⟩ := τ
  obtain ⟨hu, huv, hv, hα, ⟨hL0, hγ0, hγ1, hγK, hspeed⟩, hLc, hBu, hBv, β, hαβ, htest⟩ := hτ
  simp only at hu huv hv hα hγ0 hγ1 hγK hspeed hLc hBu hBv hαβ htest ⊢
  set K := s21Ann C (ρ₁ / 2) (2 * ρ₂)
  set L := s20cbSpeed E Q₁ Q₂ C ρ₁ ρ₂ g'
  set P := s20cbCurve γ
  have hPK : MapsTo P (Icc 0 1) K := fun t ht => by
    rw [show P t = γ ⟨t, ht⟩ from s20cb_curve_mem γ ht]; exact hγK _
  have hP0 : P 0 = Q₁ := by rw [show P 0 = γ ⟨0, ⟨le_rfl, zero_le_one⟩⟩ from s20cb_curve_mem γ _]; exact hγ0
  have hP1 : P 1 = Q₂ := by rw [show P 1 = γ ⟨1, ⟨zero_le_one, le_rfl⟩⟩ from s20cb_curve_mem γ _]; exact hγ1
  -- injectivity at `g'`
  have hLeq : (L : ℝ≥0∞) = internalEDist ((E g').toExtMetric.pt '' K) ((E g').toExtMetric.pt (P 0))
      ((E g').toExtMetric.pt (P 1)) := by
    rw [hP0, hP1]
    have hne : internalEDist ((E g').toExtMetric.pt '' K) ((E g').toExtMetric.pt Q₁)
        ((E g').toExtMetric.pt Q₂) ≠ ⊤ := by
      intro htop
      have : L = 0 := by
        change (internalEDist ((E g').toExtMetric.pt '' K) ((E g').toExtMetric.pt Q₁)
          ((E g').toExtMetric.pt Q₂)).toNNReal = 0
        rw [htop]; rfl
      exact absurd this hL0.ne'
    exact ENNReal.coe_toNNReal hne
  have hinj := s20cb_injOn_of_geodesic hL0 hLeq hPK hspeed
  -- the speed bound at `g`
  have hsp := s20cb_speed_transfer hE (hPK.mono_right hKV) hspeed
  have hcurve := s20cb_isCurve_of_speed zero_le_one hsp
  have hlen01 := s20cb_len_le_of_speed hsp
  have hlenuv := s20cb_len_le_of_speed (s20cb_speed_mono hsp hu.le hv.le)
  have hLnn : (0 : ℝ) ≤ L := NNReal.coe_nonneg L
  have hcα : 0 < c₀ * α := lt_of_le_of_lt hLnn hLc
  have hβpos : (0 : ℝ) < β := hα.trans hαβ
  -- the competitor bound at `g`
  have hT' := s20cb_tests_transfer hD hρ hKV htest
  have hlow := s20cb_global_lower (D g).toExtMetric hlen hval hρ hBu hT'
  refine ⟨hcurve, hinj, ne_top_of_le_ne_top ENNReal.ofReal_ne_top hlen01, hu, huv, hv, ?_, hα,
    ?_, ?_⟩
  · rintro _ ⟨t, ht, rfl⟩
    exact hKΩ (hPK ht)
  · refine lt_of_le_of_lt hlenuv ((ENNReal.ofReal_lt_ofReal_iff hcα).mpr ?_)
    have : (L : ℝ) * (v - u) ≤ L := by
      have h1 : v - u ≤ 1 := by linarith
      nlinarith
    linarith
  · exact lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff hβpos).mpr hαβ) hlow


/-- **Every template outcome has an admissible code.** On the field-local template with ratio
`c'' < c₀` (canonical buffer path `< c'' A`, competitor tests at `A`), a constrained geodesic of the
buffer between the template points (constrained attainment, `exists_constrained_code`) with
protected times near its ends (lower semicontinuity of the competitor tests, A.2) is an
admissible code. -/
theorem s20cb_rel_nonempty {E D : Rule p} {Q₁ Q₂ C : Space p.d} {c'' A ρ₁ ρ₂ c₀ : ℝ}
    (hA : 0 < A) (hc₀ : c'' < c₀) (hρ : 0 < ρ₁) (hQ₁ : Q₁ ∈ s21OpenAnn C ρ₁ ρ₂)
    (hQ₂ : Q₂ ∈ s21OpenAnn C ρ₁ ρ₂) {g : Distribution p.d}
    (hT : S21LocalTemplate (D g).toExtMetric (E g).toExtMetric Q₁ Q₂ C c'' A ρ₁ ρ₂) :
    ∃ τ, (g, τ) ∈ S20cbRel E D Q₁ Q₂ C ρ₁ ρ₂ c₀ := by
  obtain ⟨hEpath, hconf, hstrip⟩ := hT
  set B := s21Ann C ρ₁ ρ₂ with hB
  set K := s21Ann C (ρ₁ / 2) (2 * ρ₂) with hK
  have hcA : 0 < c'' * A := ENNReal.ofReal_pos.mp (lt_of_le_of_lt (zero_le) hEpath)
  have hc'' : 0 < c'' := by
    by_contra hneg
    have : c'' ≤ 0 := not_lt.mp hneg
    nlinarith
  have hc₀pos : 0 < c₀ := hc''.trans hc₀
  set m := c'' * A / c₀ with hm
  have hmA : m < A := by
    rw [hm, div_lt_iff₀ hc₀pos]; nlinarith
  have hm0 : 0 < m := by positivity
  set a' := (m + A) / 2 with ha'
  set aR := (m + a') / 2 with haR
  have hQ₁B : Q₁ ∈ B := ⟨hQ₁.1.le, hQ₁.2.le⟩
  have hQ₁K : Q₁ ∈ K := s21Ann_subset_buffer C hρ hQ₁B
  have hQ₂K : Q₂ ∈ K := s21Ann_subset_buffer C hρ ⟨hQ₂.1.le, hQ₂.2.le⟩
  have hne : Q₁ ≠ Q₂ := by
    rintro rfl
    have h0 : internalEDist ((D g).toExtMetric.pt '' B) ((D g).toExtMetric.pt Q₁)
        ((D g).toExtMetric.pt Q₁) = 0 := internalEDist_self ⟨Q₁, hQ₁B, rfl⟩
    rw [h0] at hconf
    exact not_lt_zero hconf
  have hfin : (E g).toExtMetric.internal K (⟨Q₁, hQ₁K⟩, ⟨Q₂, hQ₂K⟩) < ⊤ :=
    lt_of_lt_of_le hEpath le_top
  obtain ⟨code, hpos, hc0, hc1, hcK, hspeed⟩ :=
    exists_constrained_code (E g) (s21Ann_isCompact C (ρ₁ / 2) (2 * ρ₂)) ⟨Q₁, hQ₁K⟩ ⟨Q₂, hQ₂K⟩
      hne hfin
  -- the speed is below `c₀ aR`
  have hLlt : (s20cbSpeed E Q₁ Q₂ C ρ₁ ρ₂ g : ℝ) < c₀ * aR := by
    have h1 : (s20cbSpeed E Q₁ Q₂ C ρ₁ ρ₂ g : ℝ) < c'' * A :=
      ENNReal.toReal_lt_of_lt_ofReal hEpath
    have h2 : c'' * A = c₀ * m := by rw [hm]; field_simp
    have h3 : c₀ * m < c₀ * aR := mul_lt_mul_of_pos_left (by rw [haR, ha']; linarith) hc₀pos
    linarith
  -- lower semicontinuity of the competitor tests
  have hlsc1 := S15.lowerSemicontinuous_internalEDist_compact (D g) (s21Ann_isCompact C ρ₁ ρ₂)
  have hlsc2 := S15.lowerSemicontinuous_internalEDist_compact (D g)
    (s21Ann_isCompact C (ρ₁ / 2) (2 * ρ₂))
  have hSsub : s21Strips C ρ₁ ρ₂ ⊆ B := by
    intro x hx
    have hle : ρ₁ ≤ ρ₂ := (hQ₁.1.trans hQ₁.2).le
    rcases hx with h | h
    · exact ⟨h.ge, h ▸ hle⟩
    · exact ⟨h ▸ hle, h.le⟩
  have hScl : IsClosed (s21Strips C ρ₁ ρ₂) := by
    have hf : Continuous (fun x : Space p.d => cubicalRadius (x - C)) :=
      continuous_cubicalRadius.comp (continuous_id.sub continuous_const)
    exact (isClosed_eq hf continuous_const).union (isClosed_eq hf continuous_const)
  have : CompactSpace (s21Strips C ρ₁ ρ₂) :=
    isCompact_iff_compactSpace.mp ((s21Ann_isCompact C ρ₁ ρ₂).of_isClosed_subset hScl hSsub)
  set hfun : Space p.d → ℝ≥0∞ := fun x => ⨅ σ : s21Strips C ρ₁ ρ₂,
    internalEDist ((D g).toExtMetric.pt '' K) ((D g).toExtMetric.pt x)
      ((D g).toExtMetric.pt (σ : Space p.d)) with hhfun
  have hhlsc : LowerSemicontinuous hfun :=
    Appendix.lowerSemicontinuous_iInf_compact_parameter (S := Space p.d)
      (T := s21Strips C ρ₁ ρ₂)
      (f := fun q => internalEDist ((D g).toExtMetric.pt '' K) ((D g).toExtMetric.pt q.1)
        ((D g).toExtMetric.pt (q.2 : Space p.d)))
      (hlsc2.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)))
  have hhq (q : Space p.d) (hq : ∀ σ ∈ s21Strips C ρ₁ ρ₂, ENNReal.ofReal A <
      internalEDist ((D g).toExtMetric.pt '' K) ((D g).toExtMetric.pt q)
        ((D g).toExtMetric.pt σ)) :
      ENNReal.ofReal a' < hfun q :=
    lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff hA).mpr (by linarith))
      (le_iInf fun σ => (hq σ σ.2).le)
  have hopenAnn : IsOpen (s21OpenAnn C ρ₁ ρ₂) := by
    have hf : Continuous (fun x : Space p.d => cubicalRadius (x - C)) :=
      continuous_cubicalRadius.comp (continuous_id.sub continuous_const)
    exact (isOpen_lt continuous_const hf).inter (isOpen_lt hf continuous_const)
  have hpair : {q : Space p.d × Space p.d | ENNReal.ofReal a' <
      internalEDist ((D g).toExtMetric.pt '' B) ((D g).toExtMetric.pt q.1)
        ((D g).toExtMetric.pt q.2)} ∈ nhds (Q₁, Q₂) :=
    hlsc1 (Q₁, Q₂) _ (lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff hA).mpr (by linarith))
      hconf.le)
  obtain ⟨U₀, hU₀, V₀, hV₀, hUV⟩ := mem_nhds_prod_iff.mp hpair
  have hU : U₀ ∩ ({x | ENNReal.ofReal a' < hfun x} ∩ s21OpenAnn C ρ₁ ρ₂) ∈ nhds Q₁ :=
    Filter.inter_mem hU₀ (Filter.inter_mem (hhlsc Q₁ _ (hhq Q₁ fun σ hσ => (hstrip σ hσ).1))
      (hopenAnn.mem_nhds hQ₁))
  have hV : V₀ ∩ ({x | ENNReal.ofReal a' < hfun x} ∩ s21OpenAnn C ρ₁ ρ₂) ∈ nhds Q₂ :=
    Filter.inter_mem hV₀ (Filter.inter_mem (hhlsc Q₂ _ (hhq Q₂ fun σ hσ => (hstrip σ hσ).2))
      (hopenAnn.mem_nhds hQ₂))
  -- times near the ends of the extended curve
  set P := s20cbCurve code with hPdef
  have hPc : Continuous P := (ContinuousMap.IccExtendCM code).continuous
  have hP0 : P 0 = Q₁ := by
    rw [hPdef, s20cb_curve_mem code ⟨le_rfl, zero_le_one⟩]; exact hc0
  have hP1 : P 1 = Q₂ := by
    rw [hPdef, s20cb_curve_mem code ⟨zero_le_one, le_rfl⟩]; exact hc1
  rw [← hP0] at hU
  rw [← hP1] at hV
  obtain ⟨δ₁, hδ₁, hδ₁U⟩ := Metric.mem_nhds_iff.mp (hPc.continuousAt.preimage_mem_nhds hU)
  obtain ⟨δ₂, hδ₂, hδ₂V⟩ := Metric.mem_nhds_iff.mp (hPc.continuousAt.preimage_mem_nhds hV)
  set u := min (δ₁ / 2) (1 / 3) with hu
  set v := 1 - min (δ₂ / 2) (1 / 3) with hv
  have hu0 : 0 < u := lt_min (by linarith) (by norm_num)
  have hu3 : u ≤ 1 / 3 := min_le_right _ _
  have hv3 : 2 / 3 ≤ v := by have := min_le_right (δ₂ / 2) (1 / 3); rw [hv]; linarith
  have hv1 : v < 1 := by
    have : 0 < min (δ₂ / 2) (1 / 3) := lt_min (by linarith) (by norm_num)
    rw [hv]; linarith
  have hub : u ∈ Metric.ball (0 : ℝ) δ₁ := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hu0]
    have := min_le_left (δ₁ / 2) (1 / 3); linarith
  have hvb : v ∈ Metric.ball (1 : ℝ) δ₂ := by
    have h0 : 0 < min (δ₂ / 2) (1 / 3) := lt_min (by linarith) (by norm_num)
    rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (by linarith)]
    have := min_le_left (δ₂ / 2) (1 / 3); rw [hv]; linarith
  have hPu := hδ₁U hub
  have hPv := hδ₂V hvb
  have haR0 : 0 < aR := by rw [haR]; linarith
  obtain ⟨β, hβ1, hβ2⟩ := exists_rat_btwn (show aR < a' by rw [haR]; linarith)
  have hβle : ENNReal.ofReal β ≤ ENNReal.ofReal a' := ENNReal.ofReal_le_ofReal hβ2.le
  refine ⟨(code, u, v, aR), hu0, by linarith, hv1, haR0, ⟨hpos, hc0, hc1, hcK, hspeed⟩, hLlt,
    ⟨hPu.2.2.1.le, hPu.2.2.2.le⟩, ⟨hPv.2.2.1.le, hPv.2.2.2.le⟩, β, hβ1, ?_, fun σ hσ => ⟨?_, ?_⟩⟩
  · exact lt_of_le_of_lt hβle (hUV (Set.mk_mem_prod hPu.1 hPv.1))
  · exact lt_of_le_of_lt hβle (lt_of_lt_of_le hPu.2.1 (iInf_le_of_le ⟨σ, hσ⟩ le_rfl))
  · exact lt_of_le_of_lt hβle (lt_of_lt_of_le hPv.2.1 (iInf_le_of_le ⟨σ, hσ⟩ le_rfl))
end PositiveQMetric
