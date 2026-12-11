import PositiveQMetric.Appendix.A9Partitions
import SupercriticalLQGUniqueness.Frozen.LSCTendsto

/-! # Varying-distance length limits in Lemma A.9 (paper pp. 103–104) -/

noncomputable section

open Set Filter Topology HigherDimLQGMetric
open scoped ENNReal

namespace PositiveQMetric.Appendix

private theorem ennreal_liminf_add {ι : Type*} {l : Filter ι}
    (F G : ι → ℝ≥0∞) :
    liminf F l + liminf G l ≤ liminf (fun i => F i + G i) l := by
  let S : Set ℝ≥0∞ := {a | ∀ᶠ i in l, a ≤ F i}
  let T : Set ℝ≥0∞ := {a | ∀ᶠ i in l, a ≤ G i}
  have hS : S.Nonempty := ⟨0, Eventually.of_forall fun _ => bot_le⟩
  have hT : T.Nonempty := ⟨0, Eventually.of_forall fun _ => bot_le⟩
  change sSup S + sSup T ≤ _
  rw [ENNReal.sSup_add hS]
  refine iSup_le fun x => iSup_le fun hx => ?_
  rw [ENNReal.add_sSup hT]
  refine iSup_le fun y => iSup_le fun hy => ?_
  exact Filter.le_liminf_of_le (by isBoundedDefault)
    ((hx.and hy).mono fun _ h => add_le_add h.1 h.2)

/-- Finite-sum Fatou for extended nonnegative partition increments. The existing
version in `Coord.WeightedLimit` is private; this is the small general adapter needed here. -/
theorem partitionSum_le_liminf {ι J : Type*} {l : Filter ι} [l.NeBot]
    (s : Finset J) (F : J → ι → ℝ≥0∞) (G : J → ℝ≥0∞)
    (h : ∀ j ∈ s, G j ≤ liminf (F j) l) :
    (∑ j ∈ s, G j) ≤ liminf (fun i => ∑ j ∈ s, F j i) l := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
      simp only [Finset.sum_insert hj]
      exact (add_le_add (h j (Finset.mem_insert_self _ _))
        (ih fun k hk => h k (Finset.mem_insert_of_mem hk))).trans
        (ennreal_liminf_add _ _)

/-- Lemma A.9: the lower inequality for each distance increment suffices for
the lower inequality for length; no recovery sequence is required for this direction. -/
theorem curveLength_le_liminf_of_increments {X ι : Type*} {l : Filter ι} [l.NeBot]
    {D : X → X → ℝ≥0∞} {Di : ι → X → X → ℝ≥0∞}
    {P : ℝ → X} {Pi : ι → ℝ → X} {a b : ℝ}
    (hinc : ∀ s t, a ≤ s → s ≤ t → t ≤ b →
      D (P s) (P t) ≤ liminf (fun i => Di i (Pi i s) (Pi i t)) l) :
    curveLengthWith D P a b ≤ liminf (fun i => curveLengthWith (Di i) (Pi i) a b) l := by
  apply partitionSup_le
  intro p
  calc
    p.sum (fun s t => D (P s) (P t)) ≤
        liminf (fun i => p.sum (fun s t => Di i (Pi i s) (Pi i t))) l := by
      apply partitionSum_le_liminf
      intro j hj
      obtain ⟨h1, h2, h3⟩ := p.step (Finset.mem_range.mp hj)
      exact hinc _ _ h1 h2 h3
    _ ≤ liminf (fun i => curveLengthWith (Di i) (Pi i) a b) l :=
      Filter.liminf_le_liminf (Eventually.of_forall fun _ => le_partitionSup p)

/-- The existing general epigraph-convergence definition, transported from
`EReal` to the nonnegative distance carrier used for curve lengths. -/
theorem epigraph_distance_lower {X : Type*} [TopologicalSpace X]
    {D : X → X → ℝ≥0∞} {Dn : ℕ → X → X → ℝ≥0∞}
    (hD : SupercriticalLQGUniqueness.LSCTendsto
      (fun n xy => (Dn n xy.1 xy.2 : EReal)) (fun xy => (D xy.1 xy.2 : EReal)))
    {x y : X} {xn yn : ℕ → X}
    (hx : Tendsto xn atTop (𝓝 x)) (hy : Tendsto yn atTop (𝓝 y)) :
    D x y ≤ liminf (fun n => Dn n (xn n) (yn n)) atTop := by
  have h := EReal.toENNReal_le_toENNReal
    (hD.1 (fun n => (xn n, yn n)) (x, y) (hx.prodMk_nhds hy))
  have hm : Monotone EReal.toENNReal := fun _ _ h => EReal.toENNReal_le_toENNReal h
  rw [hm.map_liminf_of_continuousAt _ EReal.continuous_toENNReal.continuousAt] at h
  simpa only [Function.comp_def, EReal.toENNReal_coe] using h

/-- Lemma A.9 (pp. 103–104): length is lower semicontinuous under epigraph
convergence of distances and pointwise (in particular uniform) convergence of curves. -/
theorem curveLength_le_liminf_of_epigraph {X : Type*} [TopologicalSpace X]
    {D : X → X → ℝ≥0∞} {Dn : ℕ → X → X → ℝ≥0∞}
    {P : ℝ → X} {Pn : ℕ → ℝ → X} {a b : ℝ}
    (hD : SupercriticalLQGUniqueness.LSCTendsto
      (fun n xy => (Dn n xy.1 xy.2 : EReal)) (fun xy => (D xy.1 xy.2 : EReal)))
    (hP : ∀ t ∈ Icc a b, Tendsto (fun n => Pn n t) atTop (𝓝 (P t))) :
    curveLengthWith D P a b ≤ liminf (fun n => curveLengthWith (Dn n) (Pn n) a b) atTop := by
  apply curveLength_le_liminf_of_increments
  intro s t has hst htb
  exact epigraph_distance_lower hD (hP s ⟨has, hst.trans htb⟩)
    (hP t ⟨has.trans hst, htb⟩)

end PositiveQMetric.Appendix
