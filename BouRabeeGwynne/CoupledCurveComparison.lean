import BouRabeeGwynne.SkeletonCurveComparison
import BouRabeeGwynne.PartitionCouplingDistance
import BouRabeeGwynne.StoppedCurveLaws

/-! Push the genuine path coupling to the actual stopped-curve laws. The
comparison uses the explicitly constructed finite-partition homeomorphism;
the probabilistic loss is the mass of the exceptional paired paths. -/

open MeasureTheory ProbabilityTheory Set
open scoped unitInterval ENNReal NNReal

namespace BouRabeeGwynne

/-- A joint input law and explicit segmentwise skeleton control bound the
actual Fréchet-quotient law distance. The curve maps need only be measurable
almost everywhere under their actual marginal laws. -/
theorem levyProkhorov_curveLaws_le_of_skeleton
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {d n : ℕ}
    (μ : Measure X) (ν : Measure Y) (ρ : Measure (X × Y))
    (hfst : ρ.fst = μ) (hsnd : ρ.snd = ν)
    (f : X → NormalizedCurve d) (g : Y → NormalizedCurve d)
    (hfmeas : AEMeasurable (fun x => CurveSpace.mk (f x)) μ)
    (hgmeas : AEMeasurable (fun y => CurveSpace.mk (g y)) ν)
    (P : X → TimePartition n) (Q : Y → TimePartition n)
    (E : Set (X × Y)) (α β γ : ℝ) (r : ℝ≥0)
    (hr : ENNReal.ofReal (α + β + γ) < (r : ℝ≥0∞))
    (hbad : ρ E ≤ (r : ℝ≥0∞))
    (hf : ∀ p ∉ E, ∀ i : Fin (n + 1), ∀ t : unitInterval,
      (P p.1).left i ≤ t ∧ t ≤ (P p.1).right i →
        dist ((f p.1).path t) ((f p.1).path ((P p.1).left i)) ≤ α)
    (hvertices : ∀ p ∉ E, ∀ i : Fin (n + 1),
      dist ((f p.1).path ((P p.1).left i)) ((g p.2).path ((Q p.2).left i)) ≤ β)
    (hg : ∀ p ∉ E, ∀ i : Fin (n + 1), ∀ t : unitInterval,
      (Q p.2).left i ≤ t ∧ t ≤ (Q p.2).right i →
        dist ((g p.2).path t) ((g p.2).path ((Q p.2).left i)) ≤ γ) :
    levyProkhorovEDist (μ.map (fun x => CurveSpace.mk (f x)))
      (ν.map (fun y => CurveSpace.mk (g y))) ≤ r := by
  let F : X → CurveSpace d := fun x => CurveSpace.mk (f x)
  let G : Y → CurveSpace d := fun y => CurveSpace.mk (g y)
  have hF : AEMeasurable F (ρ.map Prod.fst) := by
    change AEMeasurable F ρ.fst
    simpa only [hfst] using hfmeas
  have hG : AEMeasurable G (ρ.map Prod.snd) := by
    change AEMeasurable G ρ.snd
    simpa only [hsnd] using hgmeas
  have hpair : AEMeasurable (fun p : X × Y => (F p.1, G p.2)) ρ :=
    (hF.comp_measurable measurable_fst).prodMk (hG.comp_measurable measurable_snd)
  let jointCurve : Measure (CurveSpace d × CurveSpace d) :=
    ρ.map (fun p => (F p.1, G p.2))
  have hσfst : jointCurve.fst = μ.map F := by
    change (ρ.map (fun p => (F p.1, G p.2))).map Prod.fst = μ.map F
    rw [measurable_fst.aemeasurable.map_map_of_aemeasurable hpair]
    change ρ.map (F ∘ Prod.fst) = μ.map F
    rw [← hF.map_map_of_aemeasurable measurable_fst.aemeasurable]
    change (ρ.fst).map F = μ.map F
    rw [hfst]
  have hσsnd : jointCurve.snd = ν.map G := by
    change (ρ.map (fun p => (F p.1, G p.2))).map Prod.snd = ν.map G
    rw [measurable_snd.aemeasurable.map_map_of_aemeasurable hpair]
    change ρ.map (G ∘ Prod.snd) = ν.map G
    rw [← hG.map_map_of_aemeasurable measurable_snd.aemeasurable]
    change (ρ.snd).map G = ν.map G
    rw [hsnd]
  apply levyProkhorovEDist_le_of_coupling _ _ jointCurve hσfst hσsnd r
  have hm : MeasurableSet {q : CurveSpace d × CurveSpace d |
      (r : ℝ≥0∞) ≤ edist q.1 q.2} :=
    measurableSet_le measurable_const (measurable_fst.edist measurable_snd)
  change (ρ.map (fun p => (F p.1, G p.2))) _ ≤ _
  rw [Measure.map_apply_of_aemeasurable hpair hm]
  apply (measure_mono ?_).trans hbad
  intro p hp
  by_contra hgood
  have hdist := (P p.1).curveSpace_edist_le_of_segment_bounds (Q p.2)
    (f p.1) (g p.2) (hf p hgood) (hvertices p hgood) (hg p hgood)
  exact (not_lt_of_ge hp) (hdist.trans_lt hr)

/-- Deterministic specialization to the exact two stopped representatives in
Theorem A, with the discrete exit index and continuous exit duration retained. -/
theorem stoppedCurves_edist_le_of_skeleton {d n : ℕ} {V : Type*}
    (pos : V → Euc d) (A : Set V) (ω : ℕ → V)
    (U : Set (Euc d)) (z : Euc d) (b : BrownianPath d)
    (P Q : TimePartition n) {α β γ : ℝ}
    (hf : ∀ i : Fin (n + 1), ∀ t : unitInterval,
      P.left i ≤ t ∧ t ≤ P.right i →
        dist (polygonalCurve pos ω ((FiniteConductanceNetwork.exitTime A ω).untopD 0) t)
          (polygonalCurve pos ω ((FiniteConductanceNetwork.exitTime A ω).untopD 0)
            (P.left i)) ≤ α)
    (hvertices : ∀ i : Fin (n + 1),
      dist (polygonalCurve pos ω ((FiniteConductanceNetwork.exitTime A ω).untopD 0)
        (P.left i)) (stoppedBrownianRepresentative U z b (Q.left i)) ≤ β)
    (hg : ∀ i : Fin (n + 1), ∀ t : unitInterval,
      Q.left i ≤ t ∧ t ≤ Q.right i →
        dist (stoppedBrownianRepresentative U z b t)
          (stoppedBrownianRepresentative U z b (Q.left i)) ≤ γ) :
    edist (stoppedPolygonalCurve pos A ω) (stoppedBrownianCurve U z b) ≤
      ENNReal.ofReal (α + β + γ) := by
  exact P.curveSpace_edist_le_of_segment_bounds Q
    ⟨polygonalCurve pos ω ((FiniteConductanceNetwork.exitTime A ω).untopD 0)⟩
    ⟨stoppedBrownianRepresentative U z b⟩ hf hvertices hg

end BouRabeeGwynne
