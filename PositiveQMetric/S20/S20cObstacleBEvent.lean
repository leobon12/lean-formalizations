import PositiveQMetric.S20.S20cObstacleBCross
import PositiveQMetric.S20.S20cSupBorelGeom
import PositiveQMetric.S20.S20CoreAssembly
import PositiveQMetric.S20.S20CoreConnect
import PositiveQMetric.A112.Interfaces.I11Close4
import PositiveQMetric.S09.R7FieldOne
import PositiveQMetric.Interfaces.I16Geometry

/-!
# S20c-ObstacleB: the local lower-bound event (completed-local, quantile)

Paper: Lemma 13.39's proof, pp. 89–90, text 4729–4736. Packet S20c-ObstacleB; see
`planning/reports/S20c-ObstacleB.md`.

For a canonical strong rule `Ecan` we fix the open Euclidean annulus `U = ann 0 (1/4) b₂`, which
contains the closed sup-norm shell `{1/2 ≤ r ≤ 9/2}`, and the events

`Low n = {g | s20obLowSample (Ecan g) U (1/(n+1)) (n+1) α}`

(internal crossing bounds `1/(n+1)` in `U` for four sphere pairs, inverse Hölder bound with constant
`n+1` and the deterministic exponent `α` of SV-13.16 for internal distances in `U` on
`{1 ≤ r ≤ 4}`), written through S20c-SupBorel's jointly Borel internal distance `s20sbIntF`.

* `s20ob_measurableSet_lowRel`: the relation in `(g, x, y)` is Borel, so the event (a universal
  quantifier over `(x, y)`) is universally measurable (`LQGMetric.UMeasurableSet.setOf_forall`);
* `s20ob_low_fiber`: it is a.s. determined by the recentred field on `U` (PreStrong locality and
  `s20l_sameInternal`);
* `s20ob_ae_exists_low`: almost surely some `Low n` holds (lower semicontinuity of the metric on the
  compact sphere pairs, and SV-13.16's inverse Hölder bound for canonical rules,
  `i11_canonical_inverseHolderA`);
* `s20ob_lowEvent`: for every `ε > 0` a deterministic `n` with `P(Low n ᶜ) ≤ ε`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ENNReal
open LQGMetric.MetricGeometry
open HigherDimLFPP.DGZ (obox)

namespace PositiveQMetric

open Assembly Interfaces HigherDimLQGMetric

/-! ### The pointwise test -/

section Pointwise
variable {d : ℕ}

/-- The local lower-bound test at a pair of points, for a function `I` of the two endpoints
(the internal distance in `U`, or its jointly Borel version). -/
def s20obLowAt (I : Space d → Space d → ℝ≥0∞) (U : Set (Space d)) (c M α : ℝ)
    (x y : Space d) : Prop :=
  x ∈ U → y ∈ U →
    (s20Rad x = 2 → s20Rad y = 3 → ENNReal.ofReal c ≤ I x y) ∧
    (s20Rad x = 3 / 2 → s20Rad y = 2 → ENNReal.ofReal c ≤ I x y) ∧
    (s20Rad x = 1 / 2 → s20Rad y = 1 → ENNReal.ofReal c ≤ I x y) ∧
    (s20Rad x = 4 → s20Rad y = 9 / 2 → ENNReal.ofReal c ≤ I x y) ∧
    (x ∈ s20cShell d 1 4 → y ∈ s20cShell d 1 4 →
      ENNReal.ofReal ‖x - y‖ ≤ ENNReal.ofReal M * I x y ^ α)

theorem s20ob_lowSample_iff (E : ExtMetric (Space d)) (U : Set (Space d)) (c M α : ℝ)
    (I : Space d → Space d → ℝ≥0∞)
    (hI : ∀ x (hx : x ∈ U) y (hy : y ∈ U), E.internal U (⟨x, hx⟩, ⟨y, hy⟩) = I x y) :
    s20obLowSample E U c M α ↔ ∀ x y, s20obLowAt I U c M α x y := by
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩ x y hx hy
    simp only [← hI x hx y hy]
    exact ⟨h1 x hx y hy, h2 x hx y hy, h3 x hx y hy, h4 x hx y hy, h5 x hx y hy⟩
  · intro h
    refine ⟨fun x hx y hy => ?_, fun x hx y hy => ?_, fun x hx y hy => ?_, fun x hx y hy => ?_,
      fun x hx y hy => ?_⟩ <;> rw [hI x hx y hy]
    · exact (h x y hx hy).1
    · exact (h x y hx hy).2.1
    · exact (h x y hx hy).2.2.1
    · exact (h x y hx hy).2.2.2.1
    · exact (h x y hx hy).2.2.2.2

theorem s20ob_lowAt_mono {I : Space d → Space d → ℝ≥0∞} {U : Set (Space d)} {c c' M M' α : ℝ}
    (hc : c' ≤ c) (hM : M ≤ M') {x y : Space d} (h : s20obLowAt I U c M α x y) :
    s20obLowAt I U c' M' α x y := by
  intro hx hy
  obtain ⟨h1, h2, h3, h4, h5⟩ := h hx hy
  have hcc : ENNReal.ofReal c' ≤ ENNReal.ofReal c := ENNReal.ofReal_le_ofReal hc
  refine ⟨fun a b => hcc.trans (h1 a b), fun a b => hcc.trans (h2 a b),
    fun a b => hcc.trans (h3 a b), fun a b => hcc.trans (h4 a b), fun a b => (h5 a b).trans ?_⟩
  gcongr

/-- **Positive crossing distances**: a lower semicontinuous metric is bounded below by a positive
constant between two distinct sup-norm spheres. -/
theorem s20ob_exists_cross_pos (D : LSCMetric (Space d)) {r₁ r₂ : ℝ} (h : r₁ ≠ r₂) :
    ∃ c : ℝ, 0 < c ∧ ∀ x y, s20Rad x = r₁ → s20Rad y = r₂ →
      ENNReal.ofReal c ≤ D.toExtMetric (x, y) := by
  set K : Set (Space d × Space d) := {x | s20Rad x = r₁} ×ˢ {y | s20Rad y = r₂} with hK
  have hS : ∀ r : ℝ, IsCompact {x : Space d | s20Rad x = r} := fun r =>
    (s20_isCompact_radLe r).of_isClosed_subset (isClosed_eq (continuous_s20Rad d) continuous_const)
      (fun x hx => le_of_eq hx)
  rcases K.eq_empty_or_nonempty with hKe | hKne
  · refine ⟨1, one_pos, fun x y hx hy => ?_⟩
    have : (x, y) ∈ K := ⟨hx, hy⟩
    rw [hKe] at this
    exact this.elim
  · obtain ⟨z, hz, hmin⟩ := (D.lowerSemicontinuous.lowerSemicontinuousOn K).exists_isMinOn hKne
      ((hS r₁).prod (hS r₂))
    have hne : z.1 ≠ z.2 := fun he => h (by rw [← hz.1, ← hz.2, he])
    have hpos : 0 < D z := by
      rcases eq_or_ne (D z) 0 with h0 | h0
      · exact absurd ((D.toExtMetric.eq_zero_iff z.1 z.2).mp h0) hne
      · exact pos_iff_ne_zero.mpr h0
    obtain ⟨r, -, hr0, hrD⟩ := ENNReal.lt_iff_exists_real_btwn.mp hpos
    refine ⟨r, ENNReal.ofReal_pos.mp hr0, fun x y hx hy => ?_⟩
    exact hrD.le.trans (hmin (show (x, y) ∈ K from ⟨hx, hy⟩))

end Pointwise

variable {p : Parameters}

local instance s20obLSCSecondCountable (d : ℕ) : SecondCountableTopology (LSCMetric (Space d)) :=
  TopologicalSpace.secondCountableTopology_induced _ _ _

/-! ### The Borel relation and the event -/

/-- The relation `(g, (x, y))` of the local lower-bound test, through the jointly Borel internal
distance. -/
def s20obLowRel (Ecan : Rule p) (U : Set (Space p.d)) (c M α : ℝ) :
    Set (Distribution p.d × (Space p.d × Space p.d)) :=
  {z | s20obLowAt (fun x y => s20sbIntF Ecan U (z.1, x, y)) U c M α z.2.1 z.2.2}

/-- The local lower-bound event. -/
def s20obLowEv (Ecan : Rule p) (U : Set (Space p.d)) (c M α : ℝ) : Set (Distribution p.d) :=
  {g | ∀ q : Space p.d × Space p.d, (g, q) ∈ s20obLowRel Ecan U c M α}

theorem s20ob_measurableSet_lowRel {Ecan : Rule p} (hB : BorelRule Ecan) {U : Set (Space p.d)}
    (hU : IsOpen U) (c M α : ℝ) : MeasurableSet (s20obLowRel Ecan U c M α) := by
  have hI : Measurable (fun z : Distribution p.d × (Space p.d × Space p.d) =>
      s20sbIntF Ecan U (z.1, z.2.1, z.2.2)) := s20sb_measurable_intF hB U
  have hx : Measurable (fun z : Distribution p.d × (Space p.d × Space p.d) => z.2.1) :=
    measurable_fst.comp measurable_snd
  have hy : Measurable (fun z : Distribution p.d × (Space p.d × Space p.d) => z.2.2) :=
    measurable_snd.comp measurable_snd
  have hrx : Measurable (fun z : Distribution p.d × (Space p.d × Space p.d) => s20Rad z.2.1) :=
    (continuous_s20Rad p.d).measurable.comp hx
  have hry : Measurable (fun z : Distribution p.d × (Space p.d × Space p.d) => s20Rad z.2.2) :=
    (continuous_s20Rad p.d).measurable.comp hy
  have hmU : ∀ f : Distribution p.d × (Space p.d × Space p.d) → Space p.d, Measurable f →
      MeasurableSet {z | f z ∈ U} := fun f hf => hU.measurableSet.preimage hf
  have hmS : ∀ f : Distribution p.d × (Space p.d × Space p.d) → Space p.d, Measurable f →
      MeasurableSet {z | f z ∈ s20cShell p.d 1 4} := fun f hf =>
    (isCompact_s20cShell (d := p.d) 1 4).isClosed.measurableSet.preimage hf
  have hEq : ∀ (f : Distribution p.d × (Space p.d × Space p.d) → ℝ), Measurable f → ∀ r : ℝ,
      MeasurableSet {z | f z = r} := fun f hf r => measurableSet_eq_fun hf measurable_const
  have hCr : MeasurableSet {z : Distribution p.d × (Space p.d × Space p.d) |
      ENNReal.ofReal c ≤ s20sbIntF Ecan U (z.1, z.2.1, z.2.2)} :=
    measurableSet_le measurable_const hI
  have hCross : ∀ r₁ r₂ : ℝ, MeasurableSet {z : Distribution p.d × (Space p.d × Space p.d) |
      s20Rad z.2.1 = r₁ → s20Rad z.2.2 = r₂ →
        ENNReal.ofReal c ≤ s20sbIntF Ecan U (z.1, z.2.1, z.2.2)} := fun r₁ r₂ =>
    (hEq _ hrx r₁).imp ((hEq _ hry r₂).imp hCr)
  have hHol : MeasurableSet {z : Distribution p.d × (Space p.d × Space p.d) |
      z.2.1 ∈ s20cShell p.d 1 4 → z.2.2 ∈ s20cShell p.d 1 4 →
        ENNReal.ofReal ‖z.2.1 - z.2.2‖ ≤
          ENNReal.ofReal M * s20sbIntF Ecan U (z.1, z.2.1, z.2.2) ^ α} := by
    refine (hmS _ hx).imp ((hmS _ hy).imp (measurableSet_le ?_ ?_))
    · exact ENNReal.measurable_ofReal.comp (continuous_norm.measurable.comp (hx.sub hy))
    · exact measurable_const.mul (hI.pow_const α)
  refine (hmU _ hx).imp ((hmU _ hy).imp ?_)
  exact ((hCross 2 3).inter ((hCross (3 / 2) 2).inter ((hCross (1 / 2) 1).inter
    ((hCross 4 (9 / 2)).inter hHol))))

theorem s20ob_nullMeasurableSet_lowEv {Ecan : Rule p} (hB : BorelRule Ecan)
    {U : Set (Space p.d)} (hU : IsOpen U) (c M α : ℝ) :
    NullMeasurableSet (s20obLowEv Ecan U c M α) (normLGFLaw p.d) := by
  have hd2 : 2 ≤ p.d := le_trans (by norm_num) p.dimension
  obtain ⟨hprob, -, -⟩ := s21_normLGFLaw_isLGFPlusCont hd2
  exact (LQGMetric.UMeasurableSet.setOf_forall
    (s20ob_measurableSet_lowRel hB hU c M α)).nullMeasurableSet _

/-- On samples where the metric topology is finer than the Euclidean one, the event is the
internal-distance sample. -/
theorem s20ob_mem_lowEv_iff (Ecan : Rule p) {g : Distribution p.d}
    (hE : Continuous (Ecan g).toExtMetric.val) {U : Set (Space p.d)} (hU : IsOpen U)
    (c M α : ℝ) :
    g ∈ s20obLowEv Ecan U c M α ↔ s20obLowSample (Ecan g).toExtMetric U c M α := by
  rw [s20ob_lowSample_iff (Ecan g).toExtMetric U c M α (fun x y => s20sbIntF Ecan U (g, x, y))
    (fun x hx y hy => s20sb_internal_eq_intF Ecan hE hU hx hy)]
  exact ⟨fun h x y => h (x, y), fun h q => h q.1 q.2⟩

theorem s20ob_lowEv_mono (Ecan : Rule p) (U : Set (Space p.d)) {c c' M M' α : ℝ}
    (hc : c' ≤ c) (hM : M ≤ M') :
    s20obLowEv Ecan U c M α ⊆ s20obLowEv Ecan U c' M' α := fun g hg q =>
  s20ob_lowAt_mono (I := fun x y => s20sbIntF Ecan U (g, x, y)) (x := q.1) (y := q.2) hc hM
    (hg q)

/-- The sample only depends on the internal distances in `U`. -/
theorem s20ob_lowSample_congr {d : ℕ} {E E' : ExtMetric (Space d)} {U : Set (Space d)}
    (h : E24SameInternal E E' U) (c M α : ℝ) :
    s20obLowSample E U c M α ↔ s20obLowSample E' U c M α := by
  have hI : E.internal U = E'.internal U := by
    funext q
    obtain ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ := q
    unfold ExtMetric.internal
    exact h x hx y hy
  unfold s20obLowSample s20obCrossAt
  rw [hI]

/-! ### Locality -/

/-- **Locality of the event**: for an open `V`, almost surely the event is determined by the
recentred field on `V`. -/
theorem s20ob_low_fiber {Ecan : Rule p} (hCan : Canonical p Ecan) (hE : Strong p Ecan)
    (V : TopologicalSpace.Opens (Space p.d)) (c M α : ℝ) :
    ∃ Good : Distribution p.d → Prop, (∀ᵐ g ∂normLGFLaw p.d, Good g) ∧
      ∀ g g', Good g → Good g' → e24Recentered V 0 1 g = e24Recentered V 0 1 g' →
        (g ∈ s20obLowEv Ecan V c M α ↔ g' ∈ s20obLowEv Ecan V c M α) := by
  have hid := i11_isNormalizedLGF_id p
  obtain ⟨FE, -, hFE⟩ := hE.2.1.locality (i11Law p) id hid.1.isLGFPlusCont V
  refine ⟨fun g => Continuous (Ecan g).toExtMetric.val ∧ sphereAvg g 1 0 = 0 ∧
    ∀ z : V × V, internal (Ecan g) V z.1 z.2 = FE (restrictTo V g) z, ?_, ?_⟩
  · filter_upwards [s20c_ae_sample p hCan hE, hid.2, hFE] with g h1 h2 h3
    exact ⟨h1.1, h2, h3⟩
  · intro g g' hg hg' hrec
    have hres : restrictTo V g = restrictTo V g' := by
      have h0 := hrec
      simp only [e24Recentered, hg.2.1, hg'.2.1, neg_zero, addConst_zero] at h0
      exact h0
    have sE := s20l_sameInternal p Ecan V FE hg.2.2 hg'.2.2 hres
    rw [s20ob_mem_lowEv_iff Ecan hg.1 V.isOpen, s20ob_mem_lowEv_iff Ecan hg'.1 V.isOpen]
    exact s20ob_lowSample_congr sE c M α

/-! ### Almost surely some level holds -/

/-- The radius of the outer edge of the fixed annulus. -/
theorem s20ob_exists_outer (d : ℕ) :
    ∃ b₂ : ℝ, 1 < b₂ ∧ ∀ z : Space d, 1 / 2 ≤ s20Rad z → s20Rad z ≤ 9 / 2 →
      z ∈ ann 0 (1 / 4) b₂ := by
  obtain ⟨R, hR⟩ := (isBounded_iff_subset_closedBall (0 : Space d)).mp
    (s20_isCompact_radLe (d := d) (9 / 2)).isBounded
  refine ⟨max R 0 + 2, by linarith [le_max_right R 0], fun z h1 h2 => ?_⟩
  have hz : ‖z‖ ≤ R := by simpa using hR (show z ∈ {x : Space d | s20Rad x ≤ 9 / 2} from h2)
  change 1 / 4 < ‖z - 0‖ ∧ ‖z - 0‖ < max R 0 + 2
  rw [sub_zero]
  constructor
  · linarith [s20ob_rad_le_norm z]
  · linarith [le_max_left R 0]

theorem s20ob_ae_exists_low {Ecan : Rule p} (hCan : Canonical p Ecan) (hE : Strong p Ecan)
    {α : ℝ} (hα : 0 < α)
    (hH : ∀ᵐ g ∂normLGFLaw p.d, ∀ K : Set (Space p.d), IsCompact K →
      ∃ C : ℝ, 0 < C ∧ ∀ x ∈ K, ∀ y ∈ K,
        ENNReal.ofReal ‖x - y‖ ≤ ENNReal.ofReal C * Ecan g (x, y) ^ α)
    {U : Set (Space p.d)} (hU : IsOpen U) :
    ∀ᵐ g ∂normLGFLaw p.d, ∃ n : ℕ,
      g ∈ s20obLowEv Ecan U (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1) α := by
  filter_upwards [s20c_ae_sample p hCan hE, hH] with g hg hHg
  set E := (Ecan g).toExtMetric with hEdef
  obtain ⟨C, hC, hCK⟩ := hHg (s20cShell p.d 1 4) (isCompact_s20cShell 1 4)
  obtain ⟨c₁, hc₁, h₁⟩ := s20ob_exists_cross_pos (Ecan g) (show (2 : ℝ) ≠ 3 by norm_num)
  obtain ⟨c₂, hc₂, h₂⟩ := s20ob_exists_cross_pos (Ecan g) (show (3 / 2 : ℝ) ≠ 2 by norm_num)
  obtain ⟨c₃, hc₃, h₃⟩ := s20ob_exists_cross_pos (Ecan g) (show (1 / 2 : ℝ) ≠ 1 by norm_num)
  obtain ⟨c₄, hc₄, h₄⟩ := s20ob_exists_cross_pos (Ecan g) (show (4 : ℝ) ≠ 9 / 2 by norm_num)
  set c := min (min c₁ c₂) (min c₃ c₄) with hcdef
  have hc : 0 < c := lt_min (lt_min hc₁ hc₂) (lt_min hc₃ hc₄)
  obtain ⟨n, hn⟩ := exists_nat_ge (max C c⁻¹)
  refine ⟨n, ?_⟩
  rw [s20ob_mem_lowEv_iff Ecan hg.1 hU]
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hcn : 1 / ((n : ℝ) + 1) ≤ c := by
    rw [div_le_iff₀ hn1]
    have : c⁻¹ ≤ (n : ℝ) + 1 := (le_max_right _ _).trans (hn.trans (by linarith))
    calc (1 : ℝ) = c * c⁻¹ := (mul_inv_cancel₀ hc.ne').symm
      _ ≤ c * ((n : ℝ) + 1) := by gcongr
  have hcross : ∀ (r₁ r₂ c' : ℝ), c ≤ c' →
      (∀ x y, s20Rad x = r₁ → s20Rad y = r₂ → ENNReal.ofReal c' ≤ E (x, y)) →
      s20obCrossAt E U r₁ r₂ (1 / ((n : ℝ) + 1)) := by
    intro r₁ r₂ c' hc' hh x hx y hy hrx hry
    calc ENNReal.ofReal (1 / ((n : ℝ) + 1)) ≤ ENNReal.ofReal c' :=
          ENNReal.ofReal_le_ofReal (hcn.trans hc')
      _ ≤ E (x, y) := hh x y hrx hry
      _ ≤ E.internal U (⟨x, hx⟩, ⟨y, hy⟩) := E.le_internal U (⟨x, hx⟩, ⟨y, hy⟩)
  refine ⟨hcross 2 3 c₁ ((min_le_left _ _).trans (min_le_left _ _)) h₁,
    hcross (3 / 2) 2 c₂ ((min_le_left _ _).trans (min_le_right _ _)) h₂,
    hcross (1 / 2) 1 c₃ ((min_le_right _ _).trans (min_le_left _ _)) h₃,
    hcross 4 (9 / 2) c₄ ((min_le_right _ _).trans (min_le_right _ _)) h₄, ?_⟩
  intro x hx y hy hxS hyS
  have hCn : C ≤ (n : ℝ) + 1 := (le_max_left _ _).trans (hn.trans (by linarith))
  calc ENNReal.ofReal ‖x - y‖ ≤ ENNReal.ofReal C * E (x, y) ^ α := hCK x hxS y hyS
    _ ≤ ENNReal.ofReal ((n : ℝ) + 1) * E.internal U (⟨x, hx⟩, ⟨y, hy⟩) ^ α := by
        gcongr
        exact E.le_internal U (⟨x, hx⟩, ⟨y, hy⟩)

/-! ### The quantile -/

/-- **The local lower-bound event** of a canonical strong rule: a fixed annulus `ann 0 (1/4) b₂`
containing `{1/2 ≤ r ≤ 9/2}`, a deterministic exponent `α`, and for every `ε > 0` a deterministic
level `n` whose event is completed-local at `(1/4, b₂)` with failure probability `≤ ε`. -/
theorem s20ob_lowEvent (p : Parameters) {Ecan : Rule p} (hCan : Canonical p Ecan)
    (hE : Strong p Ecan) :
    ∃ b₂ α : ℝ, 1 < b₂ ∧ 0 < α ∧
      (∀ z : Space p.d, 1 / 2 ≤ s20Rad z → s20Rad z ≤ 9 / 2 → z ∈ ann 0 (1 / 4) b₂) ∧
      ∀ ε : ℝ, 0 < ε → ∃ n : ℕ, ∃ G : Set (Distribution p.d),
        S20cCL p (1 / 4) b₂ G ∧ (normLGFLaw p.d).real Gᶜ ≤ ε ∧
        ∀ᵐ g ∂normLGFLaw p.d, g ∈ G →
          s20obLowSample (Ecan g).toExtMetric (ann 0 (1 / 4) b₂) (1 / ((n : ℝ) + 1))
            ((n : ℝ) + 1) α := by
  have hd2 : 2 ≤ p.d := le_trans (by norm_num) p.dimension
  obtain ⟨hprob, -, -⟩ := s21_normLGFLaw_isLGFPlusCont hd2
  set μ := normLGFLaw p.d with hμ
  obtain ⟨b₂, hb₂, hsub⟩ := s20ob_exists_outer p.d
  obtain ⟨α, hα, hH⟩ := i11_canonical_inverseHolderA (t18pdbc_xferA p hE.1)
    (s09_uniformEstimates_holds p hE.1) hCan
  refine ⟨b₂, α, hb₂, hα, hsub, fun ε hε => ?_⟩
  let V : TopologicalSpace.Opens (Space p.d) := ⟨ann 0 (1 / 4) b₂, isOpen_ann 0 _ _⟩
  have hVo : IsOpen (V : Set (Space p.d)) := V.isOpen
  set Ev : ℕ → Set (Distribution p.d) := fun n =>
    s20obLowEv Ecan (V : Set (Space p.d)) (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1) α with hEv
  have hEvm : ∀ n, NullMeasurableSet (Ev n) μ := fun n =>
    s20ob_nullMeasurableSet_lowEv hCan.1 hVo _ _ _
  set s : ℕ → Set (Distribution p.d) := fun n => (Ev n)ᶜ with hs
  have hsm : ∀ n, NullMeasurableSet (s n) μ := fun n => (hEvm n).compl
  have hanti : Antitone s := by
    intro n n' hnn' g hg hg'
    refine hg (s20ob_lowEv_mono Ecan _ ?_ ?_ hg')
    · have h1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have h2 : (n : ℝ) + 1 ≤ (n' : ℝ) + 1 := by
        have : (n : ℝ) ≤ n' := by exact_mod_cast hnn'
        linarith
      exact one_div_le_one_div_of_le h1 h2
    · have : (n : ℝ) ≤ n' := by exact_mod_cast hnn'
      linarith
  have h0 : μ (⋂ n, s n) = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [s20ob_ae_exists_low hCan hE hα hH hVo] with g hg hgs
    simp only [mem_iInter] at hgs
    obtain ⟨n, hn⟩ := hg
    exact hgs n hn
  have hlim : Tendsto (fun n => μ (s n)) atTop (𝓝 0) := by
    have ht := tendsto_measure_iInter_atTop (μ := μ) (s := s) hsm hanti ⟨0, measure_ne_top _ _⟩
    rw [h0] at ht
    exact ht
  obtain ⟨n, hn⟩ := (hlim.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 hε))).exists
  obtain ⟨Good, hGood, hfib⟩ := s20ob_low_fiber hCan hE V (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1) α
  refine ⟨n, Ev n, ⟨V, Good, subset_rfl, hEvm n, hGood, hfib⟩, ?_, ?_⟩
  · rw [measureReal_def]
    exact ENNReal.toReal_le_of_le_ofReal hε.le hn.le
  · filter_upwards [s20c_ae_sample p hCan hE] with g hg hgEv
    exact (s20ob_mem_lowEv_iff Ecan hg.1 hVo _ _ _).mp hgEv

end PositiveQMetric
