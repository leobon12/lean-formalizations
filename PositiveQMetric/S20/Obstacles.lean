import PositiveQMetric.S20.Collapse
import PositiveQMetric.Appendix.A9
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Compact geometric obstacle codes

SV-20.3, display (13.34) and Lemma 13.39, paper pp. 89–90,
text lines 4724–4746. This module proves the deterministic compactness statement.
The cutoff-weighted inverse occupation inequality is retained verbatim, as are
both positive-width moving windows and their separation. It makes no claim
that an arbitrary curve is a canonical geodesic.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology

namespace PositiveQMetric

/-- A quotient curve and the two retained crossing-time coordinates. -/
abbrev ObstacleCode (A : ℝ) (Y : Type*) [TopologicalSpace Y] :=
  C(Icc 0 A, Y) × ℝ × ℝ

/-- `false` is the incoming port time and `true` the outgoing port time. -/
def obstacleCenter {A : ℝ} {Y : Type*} [TopologicalSpace Y]
    (c : ObstacleCode A Y) (i : Bool) : ℝ :=
  if i then c.2.2 else c.2.1

theorem continuous_obstacleCenter {A : ℝ} {Y : Type*} [TopologicalSpace Y]
    (i : Bool) : Continuous (fun c : ObstacleCode A Y => obstacleCenter c i) := by
  cases i <;> simp only [obstacleCenter, Bool.false_eq_true, ↓reduceIte]
  · exact continuous_fst.comp continuous_snd
  · exact continuous_snd.comp continuous_snd

/-- Affine coordinates on a moving window. On admissible codes the argument
lies in `[0,A]`; `IccExtend` merely makes evaluation a total continuous map. -/
def obstacleWindowEval {A : ℝ} {Y : Type*} [TopologicalSpace Y]
    (hA : 0 ≤ A) (h : ℝ) (c : ObstacleCode A Y) (i : Bool) (u : ℝ) : Y :=
  IccExtend hA c.1 (obstacleCenter c i + h * u)

theorem continuous_obstacleWindowEval {A : ℝ} {Y : Type*} [TopologicalSpace Y]
    (hA : 0 ≤ A) (h : ℝ) (i : Bool) (u : ℝ) :
    Continuous (fun c : ObstacleCode A Y => obstacleWindowEval hA h c i u) := by
  apply Continuous.IccExtend
  · exact continuous_eval.comp (continuous_fst.prodMap continuous_id)
  · exact (continuous_obstacleCenter i).add continuous_const

/-- Joint continuity also allows a window parameter to move with the code. -/
theorem continuous_obstacleWindowEval_joint {A : ℝ} {Y : Type*} [TopologicalSpace Y]
    (hA : 0 ≤ A) (h : ℝ) (i : Bool) :
    Continuous (fun cu : ObstacleCode A Y × ℝ =>
      obstacleWindowEval hA h cu.1 i cu.2) := by
  apply Continuous.IccExtend
  · exact continuous_eval.comp ((continuous_fst.comp continuous_fst).prodMap continuous_id)
  · exact ((continuous_obstacleCenter i).comp continuous_fst).add
      (continuous_const.mul continuous_snd)

/-- The literal geometric class of SV-20.3. The port `B` is the closed
quotient image of the prescribed port subband of `K₁`. The two bounds on
each center say that its entire window is contained in `[0,A]`. -/
def obstacleClass {Y : Type*} [MetricSpace Y] (A M a β h τ : ℝ)
    (hA : 0 ≤ A) (χ : C(Y, ℝ)) (B : Set Y) : Set (ObstacleCode A Y) :=
  {c | (∀ s t, dist (c.1 s) (c.1 t) ≤ M * (dist s t) ^ a) ∧
    (∀ s t, χ (c.1 s) * χ (c.1 t) * dist s t ≤ M * (dist (c.1 s) (c.1 t)) ^ β) ∧
    (∀ i, h ≤ obstacleCenter c i ∧ obstacleCenter c i + h ≤ A) ∧
    (obstacleCenter c false + h + τ ≤ obstacleCenter c true - h) ∧
    (∀ i (u : Icc (-1 : ℝ) 1), obstacleWindowEval hA h c i u ∈ B)}

/-- The closed center constraints put every actual window time in `[0,A]`. -/
theorem obstacleClass_window_time_mem {Y : Type*} [MetricSpace Y]
    {A M a β h τ : ℝ} {hA : 0 ≤ A} {χ : C(Y, ℝ)} {B : Set Y}
    {c : ObstacleCode A Y} (hc : c ∈ obstacleClass A M a β h τ hA χ B)
    (hh : 0 ≤ h) (i : Bool) (u : Icc (-1 : ℝ) 1) :
    obstacleCenter c i + h * (u : ℝ) ∈ Icc (0 : ℝ) A := by
  have hb := hc.2.2.1 i
  have hu := u.property
  have hlo := mul_le_mul_of_nonneg_left hu.1 hh
  have hhi := mul_le_mul_of_nonneg_left hu.2 hh
  simp only [mul_neg, mul_one] at hlo hhi
  constructor <;> linarith [hb.1, hb.2]

/-- On every geometric obstacle window the total evaluation map is ordinary
curve evaluation at its actual time; the extension introduces no alteration. -/
theorem obstacleClass_windowEval_eq {Y : Type*} [MetricSpace Y]
    {A M a β h τ : ℝ} {hA : 0 ≤ A} {χ : C(Y, ℝ)} {B : Set Y}
    {c : ObstacleCode A Y} (hc : c ∈ obstacleClass A M a β h τ hA χ B)
    (hh : 0 ≤ h) (i : Bool) (u : Icc (-1 : ℝ) 1) :
    obstacleWindowEval hA h c i u =
      c.1 ⟨obstacleCenter c i + h * (u : ℝ), obstacleClass_window_time_mem hc hh i u⟩ :=
  IccExtend_of_mem hA c.1 (obstacleClass_window_time_mem hc hh i u)

/-- All the geometric tests in (13.34), including the moving-window tests,
are closed in the uniform curve topology and the two real time coordinates. -/
theorem isClosed_obstacleClass {Y : Type*} [MetricSpace Y]
    (A M a β h τ : ℝ) (hA : 0 ≤ A) (χ : C(Y, ℝ)) {B : Set Y}
    (hB : IsClosed B) (hβ : 0 ≤ β) :
    IsClosed (obstacleClass A M a β h τ hA χ B) := by
  have hforward : IsClosed {c : ObstacleCode A Y |
      ∀ s t, dist (c.1 s) (c.1 t) ≤ M * (dist s t) ^ a} := by
    simp only [ofPred_forall]
    exact isClosed_iInter fun s => isClosed_iInter fun t =>
      isClosed_le ((continuous_eval_const s).comp continuous_fst |>.dist
        ((continuous_eval_const t).comp continuous_fst)) continuous_const
  have hinverse : IsClosed {c : ObstacleCode A Y |
      ∀ s t, χ (c.1 s) * χ (c.1 t) * dist s t ≤ M * (dist (c.1 s) (c.1 t)) ^ β} := by
    simp only [ofPred_forall]
    apply isClosed_iInter
    intro s
    apply isClosed_iInter
    intro t
    have hs := (continuous_eval_const s).comp
      (continuous_fst : Continuous (fun c : ObstacleCode A Y => c.1))
    have ht := (continuous_eval_const t).comp
      (continuous_fst : Continuous (fun c : ObstacleCode A Y => c.1))
    exact isClosed_le (((χ.continuous.comp hs).mul (χ.continuous.comp ht)).mul
      continuous_const) (continuous_const.mul
        ((Real.continuous_rpow_const hβ).comp (hs.dist ht)))
  have hbounds : IsClosed {c : ObstacleCode A Y |
      ∀ i, h ≤ obstacleCenter c i ∧ obstacleCenter c i + h ≤ A} := by
    simp only [ofPred_forall, ofPred_and]
    exact isClosed_iInter fun i =>
      (isClosed_le continuous_const (continuous_obstacleCenter i)).inter
        (isClosed_le ((continuous_obstacleCenter i).add continuous_const) continuous_const)
  have hsep : IsClosed {c : ObstacleCode A Y |
      obstacleCenter c false + h + τ ≤ obstacleCenter c true - h} :=
    isClosed_le (((continuous_obstacleCenter false).add continuous_const).add continuous_const)
      ((continuous_obstacleCenter true).sub continuous_const)
  have hwindow : IsClosed {c : ObstacleCode A Y |
      ∀ i (u : Icc (-1 : ℝ) 1), obstacleWindowEval hA h c i u ∈ B} := by
    simp only [ofPred_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun u =>
      hB.preimage (continuous_obstacleWindowEval hA h i u)
  exact hforward.inter (hinverse.inter (hbounds.inter (hsep.inter hwindow)))

/-- SV-20.3: the geometric obstacle class is compact independently of the
field or any extended metric. This uses Appendix A.9's proved Ascoli theorem. -/
theorem isCompact_obstacleClass {Y : Type*} [MetricSpace Y] [CompactSpace Y]
    (A M a β h τ : ℝ) (hA : 0 ≤ A) (χ : C(Y, ℝ)) {B : Set Y}
    (hB : IsClosed B) (ha : 0 < a) (hβ : 0 ≤ β) (hh : 0 ≤ h) :
    IsCompact (obstacleClass A M a β h τ hA χ B) := by
  have hmod : Tendsto (fun r : ℝ => M * r ^ a) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun r : ℝ => M * r ^ a) :=
      (continuous_const : Continuous (fun _ : ℝ => M)).mul
        (Real.continuous_rpow_const ha.le)
    have ht : Tendsto (fun r : ℝ => M * r ^ a) (𝓝[>] 0) (𝓝 (M * (0 : ℝ) ^ a)) :=
      (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    simpa only [Real.zero_rpow ha.ne', mul_zero] using ht
  have hcurves := Appendix.isCompact_curveCodes (S := Icc (0 : ℝ) A)
    (isCompact_univ : IsCompact (univ : Set Y)) (fun r => M * r ^ a) hmod
  have hprod := hcurves.prod ((isCompact_Icc : IsCompact (Icc (0 : ℝ) A)).prod
    (isCompact_Icc : IsCompact (Icc (0 : ℝ) A)))
  apply hprod.of_isClosed_subset (isClosed_obstacleClass A M a β h τ hA χ hB hβ)
  intro c hc
  refine ⟨⟨fun _ => mem_univ _, hc.1⟩, ?_, ?_⟩
  · have hb := hc.2.2.1 false
    change h ≤ c.2.1 ∧ c.2.1 + h ≤ A at hb
    exact ⟨hh.trans hb.1, by linarith [hb.2]⟩
  · have hb := hc.2.2.1 true
    change h ≤ c.2.2 ∧ c.2.2 + h ≤ A at hb
    exact ⟨hh.trans hb.1, by linarith [hb.2]⟩

/-- Inside the cutoff-one region the inverse occupation test separates time
parameters. Repetition is allowed at the cemetery point, where the cutoff is zero. -/
theorem obstacleClass_injective_on_cutoff_one {Y : Type*} [MetricSpace Y]
    {A M a β h τ : ℝ} {hA : 0 ≤ A} {χ : C(Y, ℝ)} {B : Set Y}
    {c : ObstacleCode A Y} (hc : c ∈ obstacleClass A M a β h τ hA χ B)
    (hβ : 0 < β) {s t : Icc (0 : ℝ) A} (hs : χ (c.1 s) = 1)
    (ht : χ (c.1 t) = 1) (heq : c.1 s = c.1 t) : s = t := by
  have hi := hc.2.1 s t
  rw [hs, ht, one_mul, one_mul, heq, dist_self, Real.zero_rpow hβ.ne', mul_zero] at hi
  exact dist_eq_zero.mp (le_antisymm hi dist_nonneg)

#print axioms isCompact_obstacleClass
#print axioms obstacleClass_injective_on_cutoff_one

end PositiveQMetric
