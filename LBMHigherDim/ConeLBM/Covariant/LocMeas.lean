import LBMHigherDim.ConeLBM.Covariant.LocTransl
import LBMHigherDim.ConeLBM.Palm.LMeasure

/-!
# Measurability of the covariant local limit (blueprint L6, Lemma L6.4 (a))

For a measurable family `z ↦ (μ_k(z))_k` of locally finite measures (measurability of `(z, y) ↦ ∫ ψ d(winCut y j · μ_k(z))`),
the window limits are jointly measurable (`measurable_locLim`, GMC/VagueSeq's `measurable_vagueLim`), the convergent windows
form a measurable set, the window weight is measurable, every `∫⁻ F(z, ·) d(locGlue)` is measurable (through
`Σ_j ∫ dy ∫ d(locLim)`, CLBM2's `measurable_lintegral_locFin`), the atoms form a measurable set, and finally
**`measurable_covLim`**: `z ↦ covLim (μ_·(z))` is measurable.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal

namespace LBMHigherDim

open HigherDimLQGMetric GMCTilings
open HigherDimLFPP (Rd)

variable {d : ℕ}

theorem isLocallyFiniteMeasure_locSeq (μs : ℕ → Measure (Rd d)) (hlf : ∀ k, IsLocallyFiniteMeasure (μs k))
    (y : Rd d) (j k : ℕ) : IsLocallyFiniteMeasure (locSeq μs y j k) := by
  have := hlf k
  exact IsLocallyFiniteMeasure.withDensity_ofReal (continuous_winCut y j)

section Meas

variable {Z : Type*} [MeasurableSpace Z] {μs : Z → ℕ → Measure (Rd d)}
  (hlf : ∀ z k, IsLocallyFiniteMeasure (μs z k))
  (hm : ∀ (j k : ℕ) (ψ : Rd d → ℝ), Continuous ψ → HasCompactSupport ψ →
    Measurable fun p : Z × Rd d => ∫ x, ψ x ∂(locSeq (μs p.1) p.2 j k))
include hlf hm

theorem measurable_locLim (j : ℕ) : Measurable fun p : Z × Rd d => locLim (μs p.1) p.2 j :=
  measurable_vagueLim (μs := fun k (p : Z × Rd d) => locSeq (μs p.1) p.2 j k)
    (fun k p => isLocallyFiniteMeasure_locSeq _ (hlf p.1) _ _ _) fun k ψ hψ hψc => hm j k ψ hψ hψc

theorem measurableSet_winGood (j : ℕ) : MeasurableSet {p : Z × Rd d | p.2 ∈ winGood (μs p.1) j} :=
  measurableSet_exists_isVagueLimitSeq (μs := fun k (p : Z × Rd d) => locSeq (μs p.1) p.2 j k)
    (fun k p => isLocallyFiniteMeasure_locSeq _ (hlf p.1) _ _ _) fun k ψ hψ hψc => hm j k ψ hψ hψc

theorem measurable_winWeight : Measurable fun p : Z × Rd d => winWeight (μs p.1) p.2 := by
  unfold winWeight
  refine Measurable.ennreal_tsum fun j => ?_
  have hπ : Measurable fun q : (Z × Rd d) × Rd d => ((q.1.1, q.2) : Z × Rd d) :=
    measurable_fst.fst.prodMk measurable_snd
  have hS : MeasurableSet {q : (Z × Rd d) × Rd d | q.2 ∈ winGood (μs q.1.1) j} :=
    hπ (measurableSet_winGood hlf hm j)
  have hg : Measurable fun q : (Z × Rd d) × Rd d => ENNReal.ofReal (winCut q.2 j q.1.2) :=
    ((continuous_winCut_uncurry j).measurable.comp (measurable_snd.prodMk measurable_fst.snd)).ennreal_ofReal
  have e : (fun q : (Z × Rd d) × Rd d =>
      (winGood (μs q.1.1) j).indicator (fun y => ENNReal.ofReal (winCut y j q.1.2)) q.2) =
      {q : (Z × Rd d) × Rd d | q.2 ∈ winGood (μs q.1.1) j}.indicator
        fun q => ENNReal.ofReal (winCut q.2 j q.1.2) := by
    funext q
    by_cases h : q.2 ∈ winGood (μs q.1.1) j
    · rw [indicator_of_mem h, indicator_of_mem (show q ∈ {q : (Z × Rd d) × Rd d | q.2 ∈ winGood (μs q.1.1) j} from h)]
    · rw [indicator_of_notMem h,
        indicator_of_notMem (show q ∉ {q : (Z × Rd d) × Rd d | q.2 ∈ winGood (μs q.1.1) j} from h)]
  have hF : Measurable fun q : (Z × Rd d) × Rd d =>
      (winGood (μs q.1.1) j).indicator (fun y => ENNReal.ofReal (winCut y j q.1.2)) q.2 := by
    rw [e]
    exact hg.indicator hS
  exact hF.lintegral_prod_right'

/-- `z ↦ ∫⁻ F(z, ·) d(locGlue (μ_·(z)))` is measurable. -/
theorem measurable_lintegral_locGlue {F : Z × Rd d → ℝ≥0∞} (hF : Measurable F) :
    Measurable fun z => ∫⁻ x, F (z, x) ∂locGlue (μs z) := by
  have hw : Measurable fun p : Z × Rd d => (winWeight (μs p.1) p.2)⁻¹ := (measurable_winWeight hlf hm).inv
  have e : ∀ z, ∫⁻ x, F (z, x) ∂locGlue (μs z) =
      ∑' j, ∫⁻ y, ∫⁻ x, (winWeight (μs z) x)⁻¹ * F (z, x) ∂(locLim (μs z) y j) := by
    intro z
    have hz : Measurable fun x : Rd d => ((z, x) : Z × Rd d) := measurable_prodMk_left
    have hwz : Measurable fun x => (winWeight (μs z) x)⁻¹ :=
      Measurable.comp (g := fun p : Z × Rd d => (winWeight (μs p.1) p.2)⁻¹) (f := fun x : Rd d => ((z, x) : Z × Rd d)) hw hz
    have hFz : Measurable fun x => F (z, x) := Measurable.comp (g := F) (f := fun x : Rd d => ((z, x) : Z × Rd d)) hF hz
    have hLz : ∀ j, Measurable fun y => locLim (μs z) y j := fun j =>
      Measurable.comp (g := fun p : Z × Rd d => locLim (μs p.1) p.2 j) (f := fun x : Rd d => ((z, x) : Z × Rd d))
        (measurable_locLim hlf hm j) hz
    rw [locGlue, lintegral_withDensity_eq_lintegral_mul _ hwz hFz, winAvg, lintegral_sum_measure]
    refine tsum_congr fun j => ?_
    rw [Measure.lintegral_bind (hLz j).aemeasurable (hwz.mul hFz).aemeasurable]
    rfl
  simp_rw [e]
  refine Measurable.ennreal_tsum fun j => ?_
  have h2 : Measurable fun p : Z × Rd d =>
      ∫⁻ x, (winWeight (μs p.1) x)⁻¹ * F (p.1, x) ∂(locLim (μs p.1) p.2 j) :=
    measurable_lintegral_locFin (measurable_locLim hlf hm j) (fun p => isLocallyFiniteMeasure_vagueLim _)
      (f := fun q : (Z × Rd d) × Rd d => (winWeight (μs q.1.1) q.2)⁻¹ * F (q.1.1, q.2))
      ((Measurable.comp (g := fun p : Z × Rd d => (winWeight (μs p.1) p.2)⁻¹)
        (f := fun q : (Z × Rd d) × Rd d => ((q.1.1, q.2) : Z × Rd d)) hw (measurable_fst.fst.prodMk measurable_snd)).mul
        (Measurable.comp (g := F) (f := fun q : (Z × Rd d) × Rd d => ((q.1.1, q.2) : Z × Rd d)) hF
          (measurable_fst.fst.prodMk measurable_snd)))
  exact h2.lintegral_prod_right'

/-- The atoms of the glued limit form a measurable set of `(z, x)`. -/
theorem measurableSet_atom : MeasurableSet {p : Z × Rd d | locGlue (μs p.1) {p.2} = 0} := by
  have hπ : Measurable fun q : (Z × Rd d) × Rd d => ((q.1.1, q.2) : Z × Rd d) := measurable_fst.fst.prodMk measurable_snd
  have hlf' : ∀ (p : Z × Rd d) k, IsLocallyFiniteMeasure (μs p.1 k) := fun p k => hlf p.1 k
  have hm' : ∀ (j k : ℕ) (ψ : Rd d → ℝ), Continuous ψ → HasCompactSupport ψ →
      Measurable fun q : (Z × Rd d) × Rd d => ∫ x, ψ x ∂(locSeq (μs q.1.1) q.2 j k) := fun j k ψ hψ hψc =>
    Measurable.comp (g := fun p : Z × Rd d => ∫ x, ψ x ∂(locSeq (μs p.1) p.2 j k))
      (f := fun q : (Z × Rd d) × Rd d => ((q.1.1, q.2) : Z × Rd d)) (hm j k ψ hψ hψc) hπ
  have hD : MeasurableSet {q : (Z × Rd d) × Rd d | q.2 = q.1.2} :=
    measurableSet_eq_fun measurable_snd measurable_fst.snd
  have hF : Measurable fun q : (Z × Rd d) × Rd d =>
      {q : (Z × Rd d) × Rd d | q.2 = q.1.2}.indicator (fun _ => (1 : ℝ≥0∞)) q := measurable_const.indicator hD
  have h := measurable_lintegral_locGlue (μs := fun p : Z × Rd d => μs p.1) hlf' hm' hF
  have e : (fun p : Z × Rd d => ∫⁻ x, {q : (Z × Rd d) × Rd d | q.2 = q.1.2}.indicator (fun _ => (1 : ℝ≥0∞)) (p, x)
      ∂locGlue (μs p.1)) = fun p => locGlue (μs p.1) {p.2} := by
    funext p
    have e1 : (fun x => {q : (Z × Rd d) × Rd d | q.2 = q.1.2}.indicator (fun _ => (1 : ℝ≥0∞)) (p, x)) =
        ({p.2} : Set (Rd d)).indicator 1 := by
      funext x
      by_cases hx : x = p.2
      · rw [indicator_of_mem (show (p, x) ∈ {q : (Z × Rd d) × Rd d | q.2 = q.1.2} from hx),
          indicator_of_mem (show x ∈ ({p.2} : Set (Rd d)) from hx)]
        rfl
      · rw [indicator_of_notMem (show (p, x) ∉ {q : (Z × Rd d) × Rd d | q.2 = q.1.2} from hx),
          indicator_of_notMem (show x ∉ ({p.2} : Set (Rd d)) from hx)]
    simp only [e1]
    exact lintegral_indicator_one (measurableSet_singleton _)
  rw [e] at h
  exact h (measurableSet_singleton 0)

theorem measurable_atomFree_locGlue_apply {B : Set (Rd d)} (hB : MeasurableSet B) :
    Measurable fun z => atomFree (locGlue (μs z)) B := by
  have hS := measurableSet_atom hlf hm
  have hT : MeasurableSet {p : Z × Rd d | p.2 ∈ B ∧ locGlue (μs p.1) {p.2} = 0} := (measurable_snd hB).inter hS
  have e : ∀ z, atomFree (locGlue (μs z)) B =
      ∫⁻ x, {p : Z × Rd d | p.2 ∈ B ∧ locGlue (μs p.1) {p.2} = 0}.indicator (fun _ => (1 : ℝ≥0∞)) (z, x)
        ∂locGlue (μs z) := by
    intro z
    have hSz : MeasurableSet {x | locGlue (μs z) {x} = 0} := measurable_prodMk_left hS
    rw [atomFree, Measure.restrict_apply hB]
    have e1 : (fun x => {p : Z × Rd d | p.2 ∈ B ∧ locGlue (μs p.1) {p.2} = 0}.indicator (fun _ => (1 : ℝ≥0∞)) (z, x)) =
        (B ∩ {x | locGlue (μs z) {x} = 0}).indicator 1 := by
      funext x
      by_cases hx : x ∈ B ∩ {x | locGlue (μs z) {x} = 0}
      · rw [indicator_of_mem (show (z, x) ∈ {p : Z × Rd d | p.2 ∈ B ∧ locGlue (μs p.1) {p.2} = 0} from hx),
          indicator_of_mem hx]
        rfl
      · rw [indicator_of_notMem (show (z, x) ∉ {p : Z × Rd d | p.2 ∈ B ∧ locGlue (μs p.1) {p.2} = 0} from hx),
          indicator_of_notMem hx]
    simp only [e1]
    rw [lintegral_indicator_one (hB.inter hSz)]
  simp_rw [e]
  exact measurable_lintegral_locGlue hlf hm (measurable_const.indicator hT)

/-- **Measurability of the covariant local limit** (blueprint L6, Lemma L6.4 (a)). -/
theorem measurable_covLim : Measurable fun z => covLim (μs z) := by
  refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
  have hL : MeasurableSet {z | ∀ m : ℕ, atomFree (locGlue (μs z)) (ball 0 m) < ⊤} := by
    rw [setOf_forall]
    exact MeasurableSet.iInter fun m =>
      measurableSet_lt (measurable_atomFree_locGlue_apply hlf hm measurableSet_ball) measurable_const
  have e : (fun z => covLim (μs z) A) = {z | ∀ m : ℕ, atomFree (locGlue (μs z)) (ball 0 m) < ⊤}.indicator
      (fun z => atomFree (locGlue (μs z)) A) := by
    funext z
    simp only [covLim, locFinPart]
    split_ifs with h
    · rw [indicator_of_mem (show z ∈ {z | ∀ m : ℕ, atomFree (locGlue (μs z)) (ball 0 m) < ⊤} from h)]
    · rw [indicator_of_notMem (show z ∉ {z | ∀ m : ℕ, atomFree (locGlue (μs z)) (ball 0 m) < ⊤} from h)]
      rfl
  rw [e]
  exact (measurable_atomFree_locGlue_apply hlf hm hA).indicator hL

end Meas

end LBMHigherDim
