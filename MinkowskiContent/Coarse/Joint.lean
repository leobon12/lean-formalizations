import MinkowskiContent.Coarse.CoverBorel
import HigherDimLQGMetric.Sharp.CountableShell
import HigherDimLQGMetric.Events.ScaledEvent
import HigherDimLQGMetric.Field.Measurable
import HigherDimLQGMetric.Field.Affine
import HigherDimLQGMetric.Frozen.IsStrongExpMetric
import HigherDimLQGMetric.Metric.WeylMetric
import ConformalDimension.Hull.MetricMeasurabilityBasic
import ConformalDimension.Covariant.Construction

/-!
# Lemma 4.1 (a), (d): joint measurability in the metric, the position, the dilation and the radius (packet MA-2)

Source: [MC] §4.1, Lemma 4.1; blueprint `blueprint/A.md` §A4.1 (a), (d); blueprint `blueprint/B.md` §1.1, I-A3 ("measurable,
jointly in `(ω, ε, z, r, g)` with `g ∈ C(ℝ^d)`; the same for internal diameters and set distances").

* `affineMetric z r D`: `D(r · + z, r · + z)` for `r ≠ 0` (`= D` for `r = 0`), jointly Borel in `(D, z, r)`
  (`measurable_affineMetric`).
* Borel versions, all jointly in `(D, z, r, …)` and equal to the true quantities on length metrics for `r ≠ 0`:
  internal distances `D^{z+rU}(z + ru, z + rv)` (`internalAffB`), internal covering counts `N_ε(z + rC; D^{z+rU})`
  (`internalCoverNumAffB`), internal diameters `diam(z + rK; D^{z+rU})` (`diamInAffB`, HigherDimLQGMetric's `diamIn`),
  internal set distances `D^{z+rV}(z + rA, z + rB)` (`setDistInAffB`, HigherDimLQGMetric's `setDistIn`).
* Ambient counts and free-core counts of translated and dilated sets are Borel in `(D, z, r, ε)` for **every** metric
  (`measurable_coverNum_affine`, `measurable_freeCoreNum_affine`; transport lemmas `coverNum_affine`,
  `freeCoreNum_affine`).
* **Fields and perturbations** (part B's I-A3): for a strong metric `D` and an LGF-plus-continuous field `h`, a.s. every
  `D_{h+g}` (`g ∈ C(ℝ^d)`) is a length metric (`ae_forall_isLength_addFun`), and the internal counts, diameters, set
  distances and distances of `D_{h+g}` on translated/dilated sets coincide a.s., simultaneously for all
  `(g, z, r, ε)`, with a function jointly measurable in `((ω, g), z, r, ε)` (`exists_measurable_internalCoverNum_addFun`,
  `exists_measurable_diamIn_addFun`, `exists_measurable_setDistIn_addFun`, `exists_measurable_internal_addFun`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal

namespace MinkowskiContent.Coarse

open HigherDimLQGMetric
open HigherDimLFPP (Rd)
open MinkowskiContent.Endgame (internalCoverNum)

variable {d : ℕ}

/-! ## The jointly measurable pullback -/

/-- `D(r · + z, r · + z)` for `r ≠ 0`; `D` for `r = 0`. -/
def affineMetric (z : Rd d) (r : ℝ) (D : ContMetric d) : ContMetric d :=
  if hr : r = 0 then D else D.affine r hr z

theorem affineMetric_of_ne {r : ℝ} (hr : r ≠ 0) (z : Rd d) (D : ContMetric d) :
    affineMetric z r D = D.affine r hr z := dite_eq_right hr

theorem affineMetric_apply (z : Rd d) (r : ℝ) (D : ContMetric d) (x y : Rd d) :
    (affineMetric z r D).1 (x, y) = if r = 0 then D.1 (x, y) else D.1 (r • x + z, r • y + z) := by
  unfold affineMetric
  by_cases hr : r = 0
  · simp only [hr, dite_true, ite_true]
  · simp only [hr, dite_false, ite_false]
    rfl

theorem isLength_affineMetric (z : Rd d) (r : ℝ) {D : ContMetric d} (hD : D.IsLength) :
    (affineMetric z r D).IsLength := by
  unfold affineMetric
  by_cases hr : r = 0
  · simp only [hr, dite_true]; exact hD
  · simp only [hr, dite_false]; exact ContMetric.isLength_affine hr z hD

/-- **Lemma 4.1 (a)**: `(D, z, r) ↦ D(r · + z, r · + z)` is Borel. -/
theorem measurable_affineMetric :
    Measurable fun q : ContMetric d × Rd d × ℝ => affineMetric q.2.1 q.2.2 q.1 := by
  refine ConformalDimension.Covariant.measurable_contMetric_iff.2 fun p => ?_
  obtain ⟨x, y⟩ := p
  simp_rw [affineMetric_apply]
  refine Measurable.ite (measurableSet_eq_fun (measurable_snd.comp measurable_snd) measurable_const) ?_ ?_
  · exact (ConformalDimension.Hull.continuous_metric_eval.comp
      (continuous_fst.prodMk continuous_const)).measurable
  · refine (ConformalDimension.Hull.continuous_metric_eval.comp (continuous_fst.prodMk ?_)).measurable
    have h1 : Continuous fun q : ContMetric d × Rd d × ℝ => q.2.2 := continuous_snd.comp continuous_snd
    have h2 : Continuous fun q : ContMetric d × Rd d × ℝ => q.2.1 := continuous_fst.comp continuous_snd
    exact ((h1.smul continuous_const).add h2).prodMk ((h1.smul continuous_const).add h2)

/-- `(D, z, r, ε) ↦ (D(r · + z, r · + z), ε)` is Borel. -/
theorem measurable_affineMetric_radius :
    Measurable fun q : ContMetric d × Rd d × ℝ × ℝ => (affineMetric q.2.1 q.2.2.1 q.1, q.2.2.2) := by
  have h1 : Measurable fun q : ContMetric d × Rd d × ℝ × ℝ => (q.1, q.2.1, q.2.2.1) :=
    measurable_fst.prodMk (measurable_snd.fst.prodMk measurable_snd.snd.fst)
  exact (measurable_affineMetric.comp h1).prodMk measurable_snd.snd.snd

/-! ## Internal distances -/

/-- Borel version of `D^{z+rU}(z + ru, z + rv)`. -/
def internalAffB (U : Set (Rd d)) (q : (ContMetric d × Rd d × ℝ) × Rd d × Rd d) : ℝ≥0∞ :=
  (affineMetric q.1.2.1 q.1.2.2 q.1.1).chainInf U q.2.1 q.2.2

theorem measurable_internalAffB (U : Set (Rd d)) : Measurable (internalAffB (d := d) U) :=
  (ContMetric.measurable_chainInf U).comp
    ((measurable_affineMetric.comp measurable_fst).prodMk measurable_snd)

/-- **Lemma 4.1 (a)**: on length metrics, `D^{z+rU}(z + ru, z + rv) = internalAffB U ((D, z, r), u, v)`. -/
theorem internal_affine_eq_B {D : ContMetric d} (hD : D.IsLength) {U : Set (Rd d)} (hU : IsOpen U) (z : Rd d)
    {r : ℝ} (hr : r ≠ 0) (u v : Rd d) :
    D.internal ((fun x => r • x + z) '' U) (r • u + z) (r • v + z) = internalAffB U ((D, z, r), u, v) := by
  rw [← ContMetric.internal_affine hr z D U u v, internalAffB]
  simp only
  rw [affineMetric_of_ne hr]
  exact (D.affine r hr z).internal_eq_chainInf (ContMetric.isLength_affine hr z hD) hU u v

/-! ## Internal covering counts -/

/-- Borel version of `N_ε(z + rC; D^{z+rU})`. -/
def internalCoverNumAffB (U C : Set (Rd d)) (q : ContMetric d × Rd d × ℝ × ℝ) : ℕ∞ :=
  internalCoverNumB U C (affineMetric q.2.1 q.2.2.1 q.1, q.2.2.2)

theorem measurable_internalCoverNumAffB (U C : Set (Rd d)) :
    Measurable (internalCoverNumAffB (d := d) U C) :=
  (measurable_internalCoverNumB U C).comp measurable_affineMetric_radius

/-- **Lemma 4.1 (b) + (d)**: on length metrics and for `r ≠ 0`,
`N_ε(z + rC; D^{z+rU}) = internalCoverNumAffB U C (D, z, r, ε)` (`U` open, `C ⊆ U`). -/
theorem internalCoverNum_affine_eq_B {D : ContMetric d} (hD : D.IsLength) {U C : Set (Rd d)} (hU : IsOpen U)
    (hCU : C ⊆ U) (z : Rd d) {r : ℝ} (hr : r ≠ 0) (ε : ℝ) :
    internalCoverNum D ((fun x => r • x + z) '' U) ε ((fun x => r • x + z) '' C) =
      internalCoverNumAffB U C (D, z, r, ε) := by
  rw [← internalCoverNum_affine hr z D U C ε, internalCoverNumAffB]
  simp only
  rw [affineMetric_of_ne hr]
  exact internalCoverNum_eq_B _ (ContMetric.isLength_affine hr z hD) hU hCU ε

/-! ## Ambient counts and free-core counts of translated and dilated sets -/

/-- `x ↦ r x + z` as an equivalence. -/
def affEquiv {r : ℝ} (hr : r ≠ 0) (z : Rd d) : Rd d ≃ Rd d := (affineHomeomorph r hr z).toEquiv

@[simp] theorem affEquiv_apply {r : ℝ} (hr : r ≠ 0) (z x : Rd d) : affEquiv hr z x = r • x + z := rfl

/-- `N_ε(A; D(r · + z)) = N_ε(rA + z; D)`. -/
theorem coverNum_affine {r : ℝ} (hr : r ≠ 0) (z : Rd d) (D : ContMetric d) (ε : ℝ) (A : Set (Rd d)) :
    coverNum (D.affine r hr z) ε A = coverNum D ε ((fun x => r • x + z) '' A) := by
  rw [coverNum_eq_coverCount, coverNum_eq_coverCount]
  have h := coverCount_image_equiv (affEquiv hr z) (ρ := fun x c => ENNReal.ofReal ((D.affine r hr z).1 (x, c)))
    (ρ' := fun x c => ENNReal.ofReal (D.1 (x, c))) (fun x c => rfl) univ A (ENNReal.ofReal ε)
  rw [image_univ_of_surjective (affEquiv hr z).surjective] at h
  exact h.symm

theorem infEDist_pt_image_eq_biInf (D : ContMetric d) (x : Rd d) (S : Set (Rd d)) :
    Metric.infEDist (D.pt x) (D.pt '' S) = ⨅ y ∈ S, ENNReal.ofReal (D.1 (x, y)) := by
  rw [Metric.infEDist, iInf_image]
  simp only [ContMetric.edist_pt]

/-- `core_ε(C; D(r · + z)) = (r · + z)⁻¹ core_ε(rC + z; D)`. -/
theorem freeCore_affine {r : ℝ} (hr : r ≠ 0) (z : Rd d) (D : ContMetric d) (ε : ℝ) (C : Set (Rd d)) :
    freeCore (D.affine r hr z) ε C = (fun x => r • x + z) ⁻¹' freeCore D ε ((fun x => r • x + z) '' C) := by
  ext x
  simp only [freeCore, mem_ofPred_eq, mem_preimage]
  have hfr : frontier ((fun x => r • x + z) '' C) = (fun x => r • x + z) '' frontier C :=
    ((affineHomeomorph r hr z).image_frontier C).symm
  rw [infEDist_pt_image_eq_biInf, infEDist_pt_image_eq_biInf, hfr, iInf_image]
  refine and_congr ⟨fun h => ⟨x, h, rfl⟩, fun h => ?_⟩ Iff.rfl
  obtain ⟨y, hy, hyx⟩ := h
  rwa [(affEquiv hr z).injective hyx] at hy

/-- `F_ε(C; D(r · + z)) = F_ε(rC + z; D)`. -/
theorem freeCoreNum_affine {r : ℝ} (hr : r ≠ 0) (z : Rd d) (D : ContMetric d) (ε : ℝ) (C : Set (Rd d)) :
    freeCoreNum (D.affine r hr z) ε C = freeCoreNum D ε ((fun x => r • x + z) '' C) := by
  rw [freeCoreNum, freeCoreNum, coverNum_affine hr z D ε, freeCore_affine hr z D ε C,
    image_preimage_eq (f := fun x : Rd d => r • x + z) _ (affEquiv hr z).surjective]

/-- **Lemma 4.1 (b) + (d), ambient counts**: `(D, z, r, ε) ↦ N_ε(rA + z; D)` is Borel (every metric, every set). -/
theorem measurable_coverNum_affine (A : Set (Rd d)) :
    Measurable fun q : ContMetric d × Rd d × ℝ × ℝ => coverNum q.1 q.2.2.2 ((fun x => q.2.2.1 • x + q.2.1) '' A) := by
  have hm : Measurable fun q : ContMetric d × Rd d × ℝ × ℝ =>
      coverNum (affineMetric q.2.1 q.2.2.1 q.1) q.2.2.2 A :=
    (measurable_coverNum A).comp (g := fun p : ContMetric d × ℝ => coverNum p.1 p.2 A)
      (f := fun q : ContMetric d × Rd d × ℝ × ℝ => (affineMetric q.2.1 q.2.2.1 q.1, q.2.2.2))
      measurable_affineMetric_radius
  have hS : MeasurableSet {q : ContMetric d × Rd d × ℝ × ℝ | q.2.2.1 = 0} :=
    measurableSet_eq_fun (measurable_fst.comp (measurable_snd.comp measurable_snd)) measurable_const
  -- for `r = 0` the image is a point (or empty): a constant count
  have h0 : ∀ q : ContMetric d × Rd d × ℝ × ℝ, q.2.2.1 = 0 →
      coverNum q.1 q.2.2.2 ((fun x => q.2.2.1 • x + q.2.1) '' A) = if A = ∅ then 0 else 1 := by
    intro q hq
    rw [hq]
    simp only [zero_smul, zero_add]
    split_ifs with hA
    · rw [hA, image_empty]
      unfold coverNum
      rw [image_empty, Metric.externalCoveringNumber_empty]
    · rw [(nonempty_iff_ne_empty.2 hA).image_const, coverNum, image_singleton,
        Metric.externalCoveringNumber_singleton]
  have heq : (fun q : ContMetric d × Rd d × ℝ × ℝ =>
      coverNum q.1 q.2.2.2 ((fun x => q.2.2.1 • x + q.2.1) '' A)) =
      {q : ContMetric d × Rd d × ℝ × ℝ | q.2.2.1 = 0}.piecewise (fun _ => if A = ∅ then 0 else 1)
        fun q => coverNum (affineMetric q.2.1 q.2.2.1 q.1) q.2.2.2 A := by
    funext q
    by_cases hq : q.2.2.1 = 0
    · have hq' : q ∈ {q : ContMetric d × Rd d × ℝ × ℝ | q.2.2.1 = 0} := hq
      rw [piecewise_eq_of_mem _ _ _ hq', h0 q hq]
    · have hq' : q ∉ {q : ContMetric d × Rd d × ℝ × ℝ | q.2.2.1 = 0} := hq
      rw [piecewise_eq_of_notMem _ _ _ hq', affineMetric_of_ne hq, coverNum_affine hq]
  rw [heq]
  exact Measurable.piecewise hS measurable_const hm

/-- **Lemma 4.1 (c) + (d)**: `(D, z, r, ε) ↦ F_ε(rC + z; D)` is Borel for `r ≠ 0`: it agrees there with a Borel function
(every metric, every set). -/
theorem measurable_freeCoreNum_affine (C : Set (Rd d)) :
    ∃ F : ContMetric d × Rd d × ℝ × ℝ → ℕ∞, Measurable F ∧ ∀ (D : ContMetric d) (z : Rd d) (r ε : ℝ), r ≠ 0 →
      freeCoreNum D ε ((fun x => r • x + z) '' C) = F (D, z, r, ε) := by
  refine ⟨fun q => freeCoreNum (affineMetric q.2.1 q.2.2.1 q.1) q.2.2.2 C, ?_, fun D z r ε hr => ?_⟩
  · exact (measurable_freeCoreNum C).comp (g := fun p : ContMetric d × ℝ => freeCoreNum p.1 p.2 C)
      (f := fun q : ContMetric d × Rd d × ℝ × ℝ => (affineMetric q.2.1 q.2.2.1 q.1, q.2.2.2))
      measurable_affineMetric_radius
  · simp only
    rw [affineMetric_of_ne hr, freeCoreNum_affine hr]

/-! ## Internal diameters and set distances -/

/-- A fixed dense sequence of a nonempty set (junk for the empty set). -/
def cseq (S : Set (Rd d)) : ℕ → Rd d := by
  classical
  exact if h : S.Nonempty then Classical.choose (exists_denseSeq_rd h) else fun _ => 0

theorem cseq_mem {S : Set (Rd d)} (h : S.Nonempty) (n : ℕ) : cseq S n ∈ S := by
  unfold cseq
  rw [dite_eq_left h]
  exact (Classical.choose_spec (exists_denseSeq_rd h)).1 n

theorem subset_closure_cseq (S : Set (Rd d)) : S ⊆ closure (range (cseq S)) := by
  rcases S.eq_empty_or_nonempty with h | h
  · rw [h]; exact empty_subset _
  · unfold cseq
    rw [dite_eq_left h]
    exact (Classical.choose_spec (exists_denseSeq_rd h)).2

/-- Borel version of `diam(rK + z; D^{rU+z})`. -/
def diamInAffB (U K : Set (Rd d)) (q : ContMetric d × Rd d × ℝ) : ℝ≥0∞ :=
  ⨆ p : ℕ × ℕ, (affineMetric q.2.1 q.2.2 q.1).chainInf U (cseq K p.1) (cseq K p.2)

theorem measurable_diamInAffB (U K : Set (Rd d)) : Measurable (diamInAffB (d := d) U K) :=
  Measurable.iSup fun p => (ContMetric.measurable_chainInf U).comp
    (f := fun q : ContMetric d × Rd d × ℝ => (affineMetric q.2.1 q.2.2 q.1, cseq K p.1, cseq K p.2))
    (measurable_affineMetric.prodMk measurable_const)

/-- On length metrics and for `r ≠ 0`, `diam(rK + z; D^{rU+z}) = diamInAffB U K (D, z, r)` (`U` open, `K ⊆ U`,
`K` nonempty). -/
theorem diamIn_affine_eq_B {D : ContMetric d} (hD : D.IsLength) {U K : Set (Rd d)} (hU : IsOpen U) (hKU : K ⊆ U)
    (hK : K.Nonempty) (z : Rd d) {r : ℝ} (hr : r ≠ 0) :
    diamIn D ((fun x => r • x + z) '' U) ((fun x => r • x + z) '' K) = diamInAffB U K (D, z, r) := by
  rw [← diamIn_affine hr z D U K, diamInAffB]
  simp only
  rw [affineMetric_of_ne hr]
  have hL := ContMetric.isLength_affine hr z hD
  rw [diamIn, sphereDiam_eq_iSup_dense _ hL hU hKU (cseq_mem hK) (subset_closure_cseq K)]
  refine iSup_congr fun p => ?_
  exact (D.affine r hr z).internal_eq_chainInf hL hU _ _

/-- Borel version of `D^{rV+z}(rA + z, rB + z)`. -/
def setDistInAffB (V A B : Set (Rd d)) (q : ContMetric d × Rd d × ℝ) : ℝ≥0∞ :=
  ⨅ p : ℕ × ℕ, (affineMetric q.2.1 q.2.2 q.1).chainInf V (cseq A p.1) (cseq B p.2)

theorem measurable_setDistInAffB (V A B : Set (Rd d)) : Measurable (setDistInAffB (d := d) V A B) :=
  Measurable.iInf fun p => (ContMetric.measurable_chainInf V).comp
    (f := fun q : ContMetric d × Rd d × ℝ => (affineMetric q.2.1 q.2.2 q.1, cseq A p.1, cseq B p.2))
    (measurable_affineMetric.prodMk measurable_const)

/-- On length metrics and for `r ≠ 0`, `D^{rV+z}(rA + z, rB + z) = setDistInAffB V A B (D, z, r)` (`V` open, `A, B ⊆ V`
nonempty). -/
theorem setDistIn_affine_eq_B {D : ContMetric d} (hD : D.IsLength) {V A B : Set (Rd d)} (hV : IsOpen V)
    (hAV : A ⊆ V) (hBV : B ⊆ V) (hA : A.Nonempty) (hB : B.Nonempty) (z : Rd d) {r : ℝ} (hr : r ≠ 0) :
    setDistIn D ((fun x => r • x + z) '' V) ((fun x => r • x + z) '' A) ((fun x => r • x + z) '' B) =
      setDistInAffB V A B (D, z, r) := by
  rw [← setDistIn_affine hr z D V A B, setDistInAffB]
  simp only
  rw [affineMetric_of_ne hr]
  have hL := ContMetric.isLength_affine hr z hD
  rw [setDistIn_eq_iInf_dense _ hL hV hAV hBV (cseq_mem hA) (cseq_mem hB) (subset_closure_cseq A)
    (subset_closure_cseq B)]
  refine iInf_congr fun p => ?_
  exact (D.affine r hr z).internal_eq_chainInf hL hV _ _

/-- Set distances between disjoint compact sets are positive (§4.1; part B's I-A3, third bullet): for every continuous
metric, `D^V(A, B) ≥ D(A, B) > 0`. -/
theorem setDistIn_pos (D : ContMetric d) (V : Set (Rd d)) {A B : Set (Rd d)} (hA : IsCompact A)
    (hB : IsCompact B) (hAB : Disjoint A B) : 0 < setDistIn D V A B := by
  rcases A.eq_empty_or_nonempty with hAe | hAne
  · simp [setDistIn, hAe]
  rcases B.eq_empty_or_nonempty with hBe | hBne
  · simp [setDistIn, hBe]
  obtain ⟨p, hp, hmin⟩ := (hA.prod hB).exists_isMinOn (hAne.prod hBne) D.continuous_apply.continuousOn
  have hpos : 0 < D.1 p := D.apply_pos fun h => hAB.ne_of_mem hp.1 hp.2 h
  refine lt_of_lt_of_le (ENNReal.ofReal_pos.2 hpos) (le_iInf₂ fun u hu => le_iInf₂ fun v hv => ?_)
  exact (ENNReal.ofReal_le_ofReal (hmin (show (u, v) ∈ A ×ˢ B from ⟨hu, hv⟩))).trans
    (D.ofReal_le_internal V u v)

/-- **Radius integrals** (Lemma 4.1 (d)): `(p, ε) ↦ ∫ ρ(v) F(p, vε) dv` is Borel when `F` is (`F` with values in `ℕ∞`, e.g.
the Borel versions of the covering counts above). -/
theorem measurable_lintegral_radius {α : Type*} [MeasurableSpace α] {F : α × ℝ → ℕ∞} (hF : Measurable F)
    {ρ : ℝ → ℝ≥0∞} (hρ : Measurable ρ) :
    Measurable fun q : α × ℝ => ∫⁻ v, ρ v * (F (q.1, v * q.2) : ℝ≥0∞) := by
  have h : Measurable (Function.uncurry fun (q : α × ℝ) (v : ℝ) => ρ v * (F (q.1, v * q.2) : ℝ≥0∞)) := by
    refine (hρ.comp measurable_snd).mul ?_
    exact measurable_from_top.comp (hF.comp ((measurable_fst.comp measurable_fst).prodMk
      (measurable_snd.mul (measurable_snd.comp measurable_fst))))
  exact h.lintegral_prod_right'

/-! ## Fields and perturbations (part B's I-A3) -/

section Field

variable {ξ Q : ℝ} {D : DistRd d → ContMetric d}

/-- A.s. every perturbed metric `D_{h+g}` (`g ∈ C(ℝ^d)`) is a length metric. -/
theorem ae_forall_isLength_addFun (hD : IsStrongExpMetric d ξ Q D) {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {h : Ω → DistRd d} (hh : IsLGFPlusCont h P) :
    ∀ᵐ ω ∂P, ∀ g : C(Rd d, ℝ), (D (addFun (h ω) g)).IsLength := by
  filter_upwards [hD.weyl P h hh] with ω hω g
  exact isLength_of_eq_weylScale (f := g) (D := D (h ω)) _ fun x y => (hω g x y).symm

/-- `((ω, g), b) ↦ D(h(ω) + g)` composed with a Borel functional is measurable. -/
theorem measurable_comp_addFun (hD : Measurable D) {Ω : Type*} [MeasurableSpace Ω] {h : Ω → DistRd d}
    (hh : Measurable h) {β γ : Type*} [MeasurableSpace β] [MeasurableSpace γ] {G : ContMetric d × β → γ}
    (hG : Measurable G) :
    Measurable fun q : (Ω × C(Rd d, ℝ)) × β => G (D (addFun (h q.1.1) q.1.2), q.2) :=
  hG.comp ((hD.comp (measurable_addFun.comp ((hh.comp (measurable_fst.comp measurable_fst)).prodMk
    (measurable_snd.comp measurable_fst)))).prodMk measurable_snd)

/-- **Part B's I-A3, covering counts**: for an LGF-plus-continuous field `h`, a.s., simultaneously for all perturbations
`g`, positions `z`, dilations `r ≠ 0` and radii `ε`, `N_ε(rC + z; D_{h+g}^{rU+z})` is a fixed jointly measurable function of
`((ω, g), z, r, ε)` (`U` open, `C ⊆ U`). -/
theorem exists_measurable_internalCoverNum_addFun (hD : IsStrongExpMetric d ξ Q D) {Ω : Type}
    [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {h : Ω → DistRd d} (hh : IsLGFPlusCont h P)
    {U C : Set (Rd d)} (hU : IsOpen U) (hCU : C ⊆ U) :
    ∃ F : (Ω × C(Rd d, ℝ)) × Rd d × ℝ × ℝ → ℕ∞, Measurable F ∧ ∀ᵐ ω ∂P, ∀ (g : C(Rd d, ℝ)) (z : Rd d) (r ε : ℝ),
      r ≠ 0 → internalCoverNum (D (addFun (h ω) g)) ((fun x => r • x + z) '' U) ε ((fun x => r • x + z) '' C) =
        F ((ω, g), z, r, ε) := by
  refine ⟨fun q => internalCoverNumAffB U C (D (addFun (h q.1.1) q.1.2), q.2),
    measurable_comp_addFun hD.measurable hh.1 (measurable_internalCoverNumAffB U C), ?_⟩
  filter_upwards [ae_forall_isLength_addFun hD P hh] with ω hω g z r ε hr
  exact internalCoverNum_affine_eq_B (hω g) hU hCU z hr ε

/-- **Part B's I-A3, internal distances**. -/
theorem exists_measurable_internal_addFun (hD : IsStrongExpMetric d ξ Q D) {Ω : Type}
    [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {h : Ω → DistRd d} (hh : IsLGFPlusCont h P)
    {U : Set (Rd d)} (hU : IsOpen U) :
    ∃ F : (Ω × C(Rd d, ℝ)) × (Rd d × ℝ) × Rd d × Rd d → ℝ≥0∞, Measurable F ∧
      ∀ᵐ ω ∂P, ∀ (g : C(Rd d, ℝ)) (z : Rd d) (r : ℝ) (u v : Rd d), r ≠ 0 →
        (D (addFun (h ω) g)).internal ((fun x => r • x + z) '' U) (r • u + z) (r • v + z) =
          F ((ω, g), (z, r), u, v) := by
  refine ⟨fun q => internalAffB U ((D (addFun (h q.1.1) q.1.2), q.2.1), q.2.2),
    ?_, ?_⟩
  · have hG : Measurable fun q : ContMetric d × ((Rd d × ℝ) × Rd d × Rd d) =>
        internalAffB U ((q.1, q.2.1), q.2.2) :=
      (measurable_internalAffB U).comp ((measurable_fst.prodMk (measurable_fst.comp measurable_snd)).prodMk
        (measurable_snd.comp measurable_snd))
    exact measurable_comp_addFun hD.measurable hh.1 hG
  · filter_upwards [ae_forall_isLength_addFun hD P hh] with ω hω g z r u v hr
    exact internal_affine_eq_B (hω g) hU z hr u v

/-- **Part B's I-A3, internal diameters**. -/
theorem exists_measurable_diamIn_addFun (hD : IsStrongExpMetric d ξ Q D) {Ω : Type}
    [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {h : Ω → DistRd d} (hh : IsLGFPlusCont h P)
    {U K : Set (Rd d)} (hU : IsOpen U) (hKU : K ⊆ U) (hK : K.Nonempty) :
    ∃ F : (Ω × C(Rd d, ℝ)) × Rd d × ℝ → ℝ≥0∞, Measurable F ∧ ∀ᵐ ω ∂P, ∀ (g : C(Rd d, ℝ)) (z : Rd d) (r : ℝ),
      r ≠ 0 → diamIn (D (addFun (h ω) g)) ((fun x => r • x + z) '' U) ((fun x => r • x + z) '' K) =
        F ((ω, g), z, r) := by
  refine ⟨fun q => diamInAffB U K (D (addFun (h q.1.1) q.1.2), q.2),
    measurable_comp_addFun hD.measurable hh.1 (measurable_diamInAffB U K), ?_⟩
  filter_upwards [ae_forall_isLength_addFun hD P hh] with ω hω g z r hr
  exact diamIn_affine_eq_B (hω g) hU hKU hK z hr

/-- **Part B's I-A3, internal set distances**. -/
theorem exists_measurable_setDistIn_addFun (hD : IsStrongExpMetric d ξ Q D) {Ω : Type}
    [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {h : Ω → DistRd d} (hh : IsLGFPlusCont h P)
    {V A B : Set (Rd d)} (hV : IsOpen V) (hAV : A ⊆ V) (hBV : B ⊆ V) (hA : A.Nonempty) (hB : B.Nonempty) :
    ∃ F : (Ω × C(Rd d, ℝ)) × Rd d × ℝ → ℝ≥0∞, Measurable F ∧ ∀ᵐ ω ∂P, ∀ (g : C(Rd d, ℝ)) (z : Rd d) (r : ℝ),
      r ≠ 0 → setDistIn (D (addFun (h ω) g)) ((fun x => r • x + z) '' V) ((fun x => r • x + z) '' A)
        ((fun x => r • x + z) '' B) = F ((ω, g), z, r) := by
  refine ⟨fun q => setDistInAffB V A B (D (addFun (h q.1.1) q.1.2), q.2),
    measurable_comp_addFun hD.measurable hh.1 (measurable_setDistInAffB V A B), ?_⟩
  filter_upwards [ae_forall_isLength_addFun hD P hh] with ω hω g z r hr
  exact setDistIn_affine_eq_B (hω g) hV hAV hBV hA hB z hr

end Field

end MinkowskiContent.Coarse
