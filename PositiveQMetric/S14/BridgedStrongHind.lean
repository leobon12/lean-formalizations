import PositiveQMetric.Bridges.IndepPairSrcLabels
import PositiveQMetric.S14.BridgedStrongShell

/-!
# `PairSrcInputs.hind` for every rule with a.s. bounded balls (PR-SV-14, round 7)

INDEP-1's `pairSrc_hind` (Bridges/IndepPairSrcLabels.lean) proves the separated independence of
the pin-free labels `fineEdgeNorm (ruleVerPF E) ξ (srcPairG p.d) cE` from `XferS11Inputs p` and
`Canonical p E`; both enter only through `ruleVer_ae` and `ae_ruleGood`, i.e. through a.s. bounded
balls under the pinned law. The same proofs, verbatim but with `BallsAE p E` in their place
(`ruleVer_ae_of_balls`, `ae_ruleGood_of_balls`, BridgedStrongGeom), give

* `ae_pairSrc_label_of_balls`, `pairSrc_hind_of_balls` — for every `PreStrong` rule with a.s.
  bounded balls;
* `pairSrc_hind_strong` — for every STRONG rule, with no input (§13's bounded balls,
  `ballsAE_of_strong`);
* `PowerPairSrcRest.ofStrong`, `i15_R1_of_fineEdge` — R1 in IF-15's form from the canonical
  rule's fine-edge positive moments and the mixed-success sandwich only.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal NNReal
open HigherDimLFPP.Perc (Zd WithinInf)

namespace PositiveQMetric.Bridges

open Assembly S11 S14 Interfaces HigherDimLQGMetric

variable {p : Parameters} [NeZero p.d]

theorem ae_pairSrc_label_of_balls {E : Rule p} (hB : BallsAE p E)
    (hEpre : PreStrong p E) (cE : ℝ → ℝ) (zq : Fin p.d → ℚ) (n : ℕ) :
    ∀ᵐ ω ∂srcP, ∀ m b i neg,
      fineEdgeNorm (ruleVerPF E) p.ξ.1 (srcPairG p.d) cE (fun i => (zq i : ℝ)) ((1 / 2 : ℝ) ^ n)
          m b i neg ω = locLabel E hEpre cE zq n m b i neg ω := by
  have hG := ae_all_iff.mpr fun m => ae_srcPairG_eq (p := p) zq n m
  have hW := hEpre.weyl srcP (S11.srcField p.d) srcField_isLGFPlusCont
  have hL := ae_all_iff.mpr fun m => ae_all_iff.mpr fun b =>
    ae_locF E hEpre (n + m) (edgeOpen zq n m b)
  filter_upwards [ruleVer_ae_of_balls hB, hG, hW, ae_ruleGood_of_balls hB, hL] with ω hv hGω hWω hBω hLω
  intro m b i neg
  -- pin-free = pinned
  rw [show ruleVerPF E = fun ω => (ruleVer E ω).scaleR (pinFactor_pos p (S11.srcH p.d) ω) from rfl,
    fineEdgeNorm_scaleR_shift (ruleVer E) (pinFactor p (S11.srcH p.d))
      (pinFactor_pos p (S11.srcH p.d)) p.ξ.1 (srcPairG p.d)
      (fun _ r m x ω => S11.srcCoarse p.d (radIdx r + m) ω x) (S13.srcPin (S11.srcH p.d)) cE
      (fun i => (zq i : ℝ)) ((1 / 2 : ℝ) ^ n) m b i neg ω
      (fun x => by simp only [radIdx_pow]; exact hGω m x) rfl]
  -- the Weyl metric of the source field, in the edge cube
  set V := edgeOpen zq n m b with hV
  set w : Space p.d → ℝ := fun x => Real.exp (-p.ξ.1 * S11.srcCoarse p.d (n + m) ω x) with hw
  have hval : Continuous (E (S11.srcField p.d ω)).toExtMetric.val :=
    LSCMetric.continuous_val_of_bounded_balls _ fun x => by
      refine (hBω x 1 ENNReal.one_lt_top).subset fun y hy => ?_
      change (E (S11.srcField p.d ω)).toExtMetric (y, x) ≤ 1 at hy
      change (E (S11.srcField p.d ω)).toExtMetric (x, y) ≤ 1
      rwa [(E (S11.srcField p.d ω)).toExtMetric.comm x y]
  have hwc : Continuous w :=
    Real.continuous_exp.comp (continuous_const.mul (ContinuousMap.continuous _))
  have heq : ∀ x y, (E (pfFine p (n + m) ω)) (x, y) =
      (E (S11.srcField p.d ω)).toExtMetric.weightedDistOn w univ (x, y) := by
    intro x y
    have h := hWω (-S11.srcCoarse p.d (n + m) ω) x y
    have hfun : (fun z => Real.exp (p.ξ.1 * (-S11.srcCoarse p.d (n + m) ω) z)) = w := by
      funext z
      simp only [hw, ContinuousMap.neg_apply]
      ring_nf
    rw [hfun] at h
    exact h
  have hu := center_mem_edgeCube zq n m b
  have hv' := edgeTarget_mem zq n m b i neg
  have hint := S13.weighted_internal_eq (E (S11.srcField p.d ω)) (E (pfFine p (n + m) ω)) hval w hwc
    (fun _ => Real.exp_pos _) heq V ⟨_, hu⟩ ⟨_, hv'⟩
  have hloc := hLω m b (⟨_, hu⟩, ⟨_, hv'⟩)
  unfold fineEdgeNorm locLabel
  congr 1
  rw [hv, edgeBuffer_eq]
  have e := weightedDistOn_toFin (E (S11.srcField p.d ω)) w (cubePoly (edgeCube zq n m b)).openSet
    (latNode (fun i => (zq i : ℝ)) ((1 / 2 : ℝ) ^ n) m b)
    (latNode (fun i => (zq i : ℝ)) ((1 / 2 : ℝ) ^ n) m (coreEdgeTarget b i neg))
  have hw' : (fun y : Fin p.d → ℝ => Real.exp (-p.ξ.1 *
      S11.srcCoarse p.d (radIdx ((1 / 2 : ℝ) ^ n) + m) ω (coordEquiv p.d y))) =
      fun y => w (coordEquiv p.d y) := by
    funext y
    simp only [hw, radIdx_pow]
  rw [hw', e, coordEquiv_latNode, coordEquiv_latNode]
  rw [← hloc]
  exact hint.symm

theorem pairSrc_hind_of_balls {E : Rule p} (hB : BallsAE p E)
    (hEpre : PreStrong p E) (cE : ℝ → ℝ) :
    ∀ T z r, RatDyadic z r → ∀ m,
      SeparatedLabelIndependence srcP (fun b => (literalGood
        (fineEdgeNorm (ruleVerPF E) p.ξ.1 (srcPairG p.d) cE) T z r m b)ᶜ) (sepR p.d) ∧
      SeparatedLabelIndependence srcP (fun b => (niceEvent (literalGood
        (fineEdgeNorm (ruleVerPF E) p.ξ.1 (srcPairG p.d) cE) T z r) m b)ᶜ) (sepR p.d) := by
  intro T z r hA m
  obtain ⟨hz, n, rfl⟩ := hA
  choose zq hzq using hz
  have hzeq : z = fun i => (zq i : ℝ) := funext hzq
  subst hzeq
  let σ : Zd p.d → MeasurableSpace SrcΩ := fun b₀ =>
    wnsSigma srcP (srcW p.d) (siteFoot p.d zq n m b₀) (dyScale (n + m)).1
  let LG : ℕ → Zd p.d → Set SrcΩ := fun m' w =>
    {ω | ¬ WithinInf ((3 * 2 ^ m' : ℕ) : ℤ) w 0 ∨ ∀ i neg, locLabel E hEpre cE zq n m' w i neg ω ≤ T}
  have hLGm : ∀ b₀ m' w, (m' = m ∨ m' = m + 1) →
      closure (edgeCube zq n m' w).openSet ⊆ selBox zq n m b₀ → MeasurableSet[σ b₀] (LG m' w) :=
    fun b₀ m' w hm' hb => @measurableSet_goodSet SrcΩ (σ b₀) p.d _
      (fun i neg => locLabel E hEpre cE zq n m' w i neg)
      (fun i neg => measurable_locLabel E hEpre cE zq n m m' hm' b₀ w hb i neg) T
  have hlab := ae_pairSrc_label_of_balls hB hEpre cE zq n
  have hgood : ∀ᵐ ω ∂srcP, ∀ m' w,
      (ω ∈ literalGood (fineEdgeNorm (ruleVerPF E) p.ξ.1 (srcPairG p.d) cE) T
        (fun i => (zq i : ℝ)) ((1 / 2 : ℝ) ^ n) m' w ↔ ω ∈ LG m' w) := by
    filter_upwards [hlab] with ω hω m' w
    simp only [literalGood, LG, mem_ofPred_eq, hω]
  have hdisj : ∀ S : Finset (Zd p.d),
      (∀ x ∈ S, ∀ y ∈ S, x ≠ y → ¬ WithinInf (sepR p.d : ℤ) x y) →
      Pairwise fun a b : S => Disjoint (siteFoot p.d zq n m a.1) (siteFoot p.d zq n m b.1) := by
    intro S hS a b hab
    exact siteFoot_disjoint zq n m (hS a.1 a.2 b.1 b.2 fun h => hab (Subtype.ext h))
  constructor
  · intro S hS
    have hi : iIndepSet (fun b : S => (LG m b.1)ᶜ) srcP :=
      e24_independent_fine_labels (srcW_spec p.d) (fun b : S => siteFoot p.d zq n m b.1)
        (hdisj S hS) (fun _ => (dyScale (n + m)).1) _ fun b =>
          @measurableSet_compl_goodSet SrcΩ (σ b.1) p.d _
            (fun i neg => locLabel E hEpre cE zq n m b.1 i neg)
            (fun i neg => measurable_locLabel E hEpre cE zq n m m (Or.inl rfl) b.1 b.1
              (closure_edgeCube_subset zq n m b.1) i neg) T
    refine iIndepSet_of_ae_eq hi fun b => ?_
    filter_upwards [hgood] with ω hω
    exact propext (not_congr (hω m b.1))
  · intro S hS
    have hi : iIndepSet (fun b : S => (LG m b.1 ∩
        ⋂ w : Zd p.d, ({_ω | ¬ WithinInf 6 w (2 • b.1)} ∪ LG (m + 1) w))ᶜ) srcP :=
      e24_independent_fine_labels (srcW_spec p.d) (fun b : S => siteFoot p.d zq n m b.1)
        (hdisj S hS) (fun _ => (dyScale (n + m)).1) _ fun b =>
          @measurableSet_compl_niceSet SrcΩ (σ b.1) (Zd p.d) _ (LG m b.1)
            (hLGm b.1 m b.1 (Or.inl rfl) (closure_edgeCube_subset zq n m b.1))
            (fun w => WithinInf 6 w (2 • b.1)) (LG (m + 1))
            (fun w hw => hLGm b.1 (m + 1) w (Or.inr rfl)
              (closure_edgeCube_succ_subset zq n m b.1 w hw))
    refine iIndepSet_of_ae_eq hi fun b => ?_
    filter_upwards [hgood] with ω hω
    refine propext (not_congr ?_)
    rw [niceEvent_eq']
    simp only [mem_inter_iff, mem_iInter, mem_union, mem_ofPred_eq, hω]

/-- **Separated label independence for every strong rule**, no input. -/
theorem pairSrc_hind_strong {E : Rule p} (hE : Strong p E) (cE : ℝ → ℝ) :
    ∀ T z r, RatDyadic z r → ∀ m,
      SeparatedLabelIndependence srcP (fun b => (literalGood
        (fineEdgeNorm (ruleVerPF E) p.ξ.1 (srcPairG p.d) cE) T z r m b)ᶜ) (sepR p.d) ∧
      SeparatedLabelIndependence srcP (fun b => (niceEvent (literalGood
        (fineEdgeNorm (ruleVerPF E) p.ξ.1 (srcPairG p.d) cE) T z r) m b)ᶜ) (sepR p.d) :=
  pairSrc_hind_of_balls (ballsAE_of_strong hE) hE.2.1 cE

end PositiveQMetric.Bridges

namespace PositiveQMetric.S14

open Assembly S11 Interfaces Bridges

variable {p : Parameters}

/-- **The fine-edge positive moments of one rule at the power profile** (SV-14.12's upper
moments; for a canonical rule, Theorem 11.1(3) via §12, PR-SV-10). -/
structure PowerFineEdgeMoments (p : Parameters) [NeZero p.d] (E : Rule p) where
  τ : ℝ
  a : ℝ
  hτ : 0 < τ
  hτ5 : τ < 1 / 5
  ha : 0 < a
  hdecay : (p.d : ℝ) - a * τ < 0
  pm : ℝ
  hpm : 0 < pm
  Cm : ℝ≥0∞
  hCm : Cm ≠ ⊤
  hYm : ∀ z r m b i neg, Measurable
    (fineEdgeNorm (ruleVerPF E) p.ξ.1 (srcPairG p.d) (i15PowerProfile p) z r m b i neg)
  hmomY : ∀ z r, 0 < r → ∀ m b i neg, (∫⁻ ω, fineEdgeNorm (ruleVerPF E) p.ξ.1 (srcPairG p.d)
    (i15PowerProfile p) z r m b i neg ω ^ pm ∂srcP) ≤ Cm

/-- The E-side remainder for a strong rule: `hind` is `pairSrc_hind_strong`. -/
def PowerPairSrcRest.ofStrong [NeZero p.d] {E : Rule p} (hE : Strong p E)
    (M : PowerFineEdgeMoments p E) : PowerPairSrcRest p E where
  τ := M.τ
  a := M.a
  hτ := M.hτ
  hτ5 := M.hτ5
  ha := M.ha
  hdecay := M.hdecay
  pm := M.pm
  hpm := M.hpm
  Cm := M.Cm
  hCm := M.hCm
  hYm := M.hYm
  hmomY := M.hmomY
  R := sepR p.d
  hind := pairSrc_hind_strong hE (i15PowerProfile p)

/-- **R1 in IF-15's exact form from two inputs**: the canonical rule's fine-edge positive moments
at the power profile, and the mixed-success sandwich for each strong competitor. -/
theorem i15_R1_of_fineEdge (p : Parameters)
    (hmomE : ∀ Ecan : Rule p, Canonical p Ecan → Strong p Ecan → Normalized Ecan →
      ∀ _ : NeZero p.d, Nonempty (PowerFineEdgeMoments p Ecan))
    (hloc : ∀ Ecan : Rule p, Canonical p Ecan → Strong p Ecan → Normalized Ecan →
      ∀ D : Rule p, Strong p D →
        ∃ a b : ℝ, 0 < a ∧ a < b ∧ E24MixedSuccessLocalTestInput p D Ecan a b) :
    ∀ Ecan : Rule p, Canonical p Ecan → Strong p Ecan → Normalized Ecan →
      I15StrongProfileDenseInput p Ecan (i15PowerProfile p) :=
  i15_R1_of_strongSrc p
    (fun Ecan hCan hE hN hNZ => ⟨PowerPairSrcRest.ofStrong hE (hmomE Ecan hCan hE hN hNZ).some⟩)
    hloc

end PositiveQMetric.S14

#print axioms PositiveQMetric.Bridges.ae_pairSrc_label_of_balls
#print axioms PositiveQMetric.Bridges.pairSrc_hind_of_balls
#print axioms PositiveQMetric.Bridges.pairSrc_hind_strong
#print axioms PositiveQMetric.S14.PowerPairSrcRest.ofStrong
#print axioms PositiveQMetric.S14.i15_R1_of_fineEdge
