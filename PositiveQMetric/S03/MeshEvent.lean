import PositiveQMetric.S03.Decomposition
import PositiveQMetric.S03.MeshLabels
import HigherDimLQGMetric.DGZ.AcrossAroundTools
import Mathlib.MeasureTheory.Measure.Real

/-!
# Measurable good-mesh events and their summable failure tails

SV-03.8, paper (3.4), text lines 794–827. The cutoff `n` is fixed;
the event intersects only the finitely many levels in `[M-1,n)`.
This module separates the finite-configuration probability calculation from
the field locality supplying its Peierls hypotheses.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set
open HigherDimLFPP HigherDimLFPP.Perc HigherDimLQGMetric.DGZ
open scoped NNReal ENNReal
namespace PositiveQMetric

/-- The literal deterministic summand on the right of (3.4), with `c=log 2`. -/
def meshTailWeight (d m : ℕ) : ℝ :=
  (2 : ℝ) ^ (d * m) * Real.exp (-Real.log 2 * (1 + (m : ℝ)) ^ 2)

theorem meshTailWeight_nonneg (d m : ℕ) : 0 ≤ meshTailWeight d m := by
  unfold meshTailWeight
  positivity

theorem summable_meshTailWeight (d : ℕ) : Summable (meshTailWeight d) := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hgeom : Summable fun m : ℕ => Real.exp (-Real.log 2) ^ m :=
    summable_geometric_of_abs_lt_one (by
      rw [abs_of_pos (Real.exp_pos _)]
      exact Real.exp_lt_one_iff.mpr (by linarith))
  have htail : Summable fun m : ℕ => meshTailWeight d (m + d) := by
    apply Summable.of_nonneg_of_le (fun m => meshTailWeight_nonneg d (m + d)) _ hgeom
    intro m
    unfold meshTailWeight
    rw [← Real.exp_log (by positivity : (0 : ℝ) < 2 ^ (d * (m + d))),
      Real.log_pow, ← Real.exp_add, ← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    push_cast
    have hd : 0 ≤ (d : ℝ) := by positivity
    have hm : 0 ≤ (m : ℝ) := by positivity
    nlinarith [mul_nonneg hd hm, sq_nonneg (m : ℝ), sq_nonneg (d : ℝ)]
  exact (summable_nat_add_iff d).mp htail

/-- A measurable probability-one subset on which every integer split holds.
Taking a measurable hull of the null failure set requires no completeness. -/
def regularSplitEvent {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (ρ : Mollifier d) (H X : ℝ≥0 → Ω → C(Space d, ℝ))
    (F : CutoffPair → Ω → C(Space d, ℝ)) : Set Ω :=
  (toMeasurable P {ω | ¬ ∀ (m n : ℕ) (hmn : m ≤ n), ∀ x,
    X n ω x = coarseConvolution ρ (fun t => H t ω) m n x +
      F (natCutoffs m n hmn) ω x})ᶜ

theorem measurableSet_regularSplitEvent {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (ρ : Mollifier d) (H X : ℝ≥0 → Ω → C(Space d, ℝ))
    (F : CutoffPair → Ω → C(Space d, ℝ)) :
    MeasurableSet (regularSplitEvent P ρ H X F) := (measurableSet_toMeasurable _ _).compl

theorem regularSplitEvent_compl_null {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {ρ : Mollifier d} {H X : ℝ≥0 → Ω → C(Space d, ℝ)}
    {F : CutoffPair → Ω → C(Space d, ℝ)}
    (h210 : ConvolutionDecompositionInput P ρ H X F) :
    P (regularSplitEvent P ρ H X F)ᶜ = 0 := by
  simp only [regularSplitEvent, compl_compl, measure_toMeasurable]
  exact (ae_iff.mp (fine_convolution_regular h210))

theorem regularSplitEvent_split {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {ρ : Mollifier d} {H X : ℝ≥0 → Ω → C(Space d, ℝ)}
    {F : CutoffPair → Ω → C(Space d, ℝ)} {ω : Ω}
    (hω : ω ∈ regularSplitEvent P ρ H X F) : ∀ (m n : ℕ) (hmn : m ≤ n), ∀ x,
      X n ω x = coarseConvolution ρ (fun t => H t ω) m n x +
        F (natCutoffs m n hmn) ω x := by
  by_contra h
  exact hω (subset_toMeasurable P _ h)

/-- The explicit finite intersection defining `G_{M,n}`. -/
def goodMeshEvent {d : ℕ} {Ω : Type*} (Reg : Set Ω)
    (Good Nice : ℕ → Zd d → Set Ω) (M n : ℕ) : Set Ω :=
  Reg ∩ {ω | ∀ m ∈ Finset.Ico (M - 1) n,
    SmallClusters {v | ω ∈ Good m v} (2 * (1 + m) ^ 2) ∧
    SmallClusters {v | ω ∈ Nice m v} (2 * (1 + m) ^ 2)}

theorem measurableSet_smallClusters {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (Labels : Zd d → Set Ω) (hm : ∀ v, MeasurableSet (Labels v))
    (F : Finset (Zd d)) (hsupport : ∀ v, v ∉ F → Labels v = univ) (D : ℕ) :
    MeasurableSet {ω | SmallClusters {v | ω ∈ Labels v} D} := by
  have h := measurableSet_setOf_config (fun v => (Labels v)ᶜ) F
    (fun v hv => by rw [hsupport v hv, compl_univ]) (fun v => (hm v).compl)
    (fun O => SmallClusters O D)
  simpa only [mem_compl_iff, not_not] using h

theorem measurableSet_goodMeshEvent {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (Reg : Set Ω) (hReg : MeasurableSet Reg) (Good Nice : ℕ → Zd d → Set Ω)
    (hmG : ∀ m v, MeasurableSet (Good m v)) (hmN : ∀ m v, MeasurableSet (Nice m v))
    (F : ℕ → Finset (Zd d))
    (hFG : ∀ m v, v ∉ F m → Good m v = univ)
    (hFN : ∀ m v, v ∉ F m → Nice m v = univ) (M n : ℕ) :
    MeasurableSet (goodMeshEvent Reg Good Nice M n) := by
  apply hReg.inter
  have heq : {ω | ∀ m ∈ Finset.Ico (M - 1) n,
      SmallClusters {v | ω ∈ Good m v} (2 * (1 + m) ^ 2) ∧
      SmallClusters {v | ω ∈ Nice m v} (2 * (1 + m) ^ 2)} =
      ⋂ m ∈ Finset.Ico (M - 1) n,
        {ω | SmallClusters {v | ω ∈ Good m v} (2 * (1 + m) ^ 2)} ∩
        {ω | SmallClusters {v | ω ∈ Nice m v} (2 * (1 + m) ^ 2)} := by
    ext ω
    simp only [mem_setOf_eq, mem_iInter, mem_inter_iff]
  rw [heq]
  exact Finset.measurableSet_biInter _ fun m _ =>
    (measurableSet_smallClusters (Good m) (hmG m) (F m) (hFG m) _).inter
      (measurableSet_smallClusters (Nice m) (hmN m) (F m) (hFN m) _)

/-- One level of the event bound, reusing the library's measured Peierls event. -/
theorem smallClusters_failure_le_weight {d : ℕ} {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) (Labels : Zd d → Set Ω) (R N m : ℕ) (ε θ : ℝ≥0∞)
    (hε : ∀ v, P (Labels v)ᶜ ≤ ε)
    (hPB : ProductBound P (fun v => (Labels v)ᶜ) R) (hθ : θ ≤ 1)
    (hεθ : ε ≤ θ ^ ((R + 1) ^ d)) (h3 : (3 : ℝ≥0∞) ^ d * θ ≤ 2⁻¹)
    (hN : ∀ v ω, ω ∉ Labels v → WithinInf ((N * 2 ^ m : ℕ) : ℤ) v 0) :
    (P {ω | ¬ SmallClusters {v | ω ∈ Labels v} (2 * (1 + m) ^ 2)}).toReal ≤
      (2 * (N : ℝ) + 1) ^ d * meshTailWeight d m := by
  have h := measure_not_smallClusters_le P (fun v => (Labels v)ᶜ) R ε θ
    hε hPB hθ hεθ h3 (N * 2 ^ m) (2 * (1 + m) ^ 2) hN
  simp only [mem_compl_iff, not_not] at h
  have hdiv : 2 * (1 + m) ^ 2 / 2 = (1 + m) ^ 2 := by omega
  have hr := ENNReal.toReal_mono (by finiteness) h
  simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_add,
    ENNReal.toReal_ofNat, ENNReal.toReal_natCast, ENNReal.toReal_one,
    ENNReal.toReal_inv, hdiv] at hr
  rw [ENNReal.toReal_add (by finiteness) (by finiteness)] at hr
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofNat, ENNReal.toReal_natCast,
    ENNReal.toReal_one] at hr
  have hcount : (2 * ((N * 2 ^ m : ℕ) : ℝ) + 1) ^ d ≤
      (2 * (N : ℝ) + 1) ^ d * (2 : ℝ) ^ (d * m) := by
    have hp : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
    have hbase : 2 * ((N * 2 ^ m : ℕ) : ℝ) + 1 ≤
        (2 * (N : ℝ) + 1) * (2 : ℝ) ^ m := by push_cast; nlinarith
    calc _ ≤ ((2 * (N : ℝ) + 1) * (2 : ℝ) ^ m) ^ d :=
        pow_le_pow_left₀ (by positivity) hbase d
      _ = _ := by rw [mul_pow, ← pow_mul, Nat.mul_comm m d]
  have hexp : ((2 : ℝ)⁻¹) ^ ((1 + m) ^ 2) =
      Real.exp (-Real.log 2 * (1 + (m : ℝ)) ^ 2) := by
    rw [← Real.exp_log (by norm_num : (0 : ℝ) < 2⁻¹), ← Real.exp_nat_mul, Real.log_inv]
    push_cast
    congr 1
    ring
  rw [hexp] at hr
  exact hr.trans (by
    unfold meshTailWeight
    nlinarith [mul_le_mul_of_nonneg_right hcount
      (Real.exp_pos (-Real.log 2 * (1 + (m : ℝ)) ^ 2)).le])

/-- The finite union bound and its enlargement to the exact infinite tail in (3.4).
No union over cutoffs or endpoints is taken. -/
theorem good_mesh_event_of_peierls {d : ℕ} {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (Reg : Set Ω) (hReg : MeasurableSet Reg)
    (hReg0 : P Regᶜ = 0) (Good Nice : ℕ → Zd d → Set Ω)
    (hmG : ∀ m v, MeasurableSet (Good m v)) (hmN : ∀ m v, MeasurableSet (Nice m v))
    (R N : ℕ) (ε θ : ℝ≥0∞) (hθ : θ ≤ 1)
    (hεθ : ε ≤ θ ^ ((R + 1) ^ d)) (h3 : (3 : ℝ≥0∞) ^ d * θ ≤ 2⁻¹)
    (hεG : ∀ m v, P (Good m v)ᶜ ≤ ε) (hεN : ∀ m v, P (Nice m v)ᶜ ≤ ε)
    (hPBG : ∀ m, ProductBound P (fun v => (Good m v)ᶜ) R)
    (hPBN : ∀ m, ProductBound P (fun v => (Nice m v)ᶜ) R)
    (hNG : ∀ m v ω, ω ∉ Good m v → WithinInf ((N * 2 ^ m : ℕ) : ℤ) v 0)
    (hNN : ∀ m v ω, ω ∉ Nice m v → WithinInf ((N * 2 ^ m : ℕ) : ℤ) v 0)
    (M n : ℕ) :
    MeasurableSet (goodMeshEvent Reg Good Nice M n) ∧
      (P (goodMeshEvent Reg Good Nice M n)ᶜ).toReal ≤
        (2 * (2 * (N : ℝ) + 1) ^ d) * ∑' m : ℕ,
          if M - 1 ≤ m then meshTailWeight d m else 0 := by
  have hFG : ∀ m v, v ∉ boxF 0 (N * 2 ^ m) → Good m v = univ := by
    intro m v hv
    apply eq_univ_of_forall
    intro ω
    by_contra h
    exact hv (mem_boxF.mpr (hNG m v ω h))
  have hFN : ∀ m v, v ∉ boxF 0 (N * 2 ^ m) → Nice m v = univ := by
    intro m v hv
    apply eq_univ_of_forall
    intro ω
    by_contra h
    exact hv (mem_boxF.mpr (hNN m v ω h))
  refine ⟨measurableSet_goodMeshEvent Reg hReg Good Nice hmG hmN
    (fun m => boxF 0 (N * 2 ^ m)) hFG hFN M n, ?_⟩
  let FG := fun m => {ω | ¬ SmallClusters {v | ω ∈ Good m v} (2 * (1 + m) ^ 2)}
  let FN := fun m => {ω | ¬ SmallClusters {v | ω ∈ Nice m v} (2 * (1 + m) ^ 2)}
  have heq : (goodMeshEvent Reg Good Nice M n)ᶜ =
      Regᶜ ∪ ⋃ m ∈ Finset.Ico (M - 1) n, FG m ∪ FN m := by
    ext ω
    simp only [goodMeshEvent, mem_compl_iff, mem_inter_iff, mem_setOf_eq,
      not_and_or, not_forall, not_and, mem_union, mem_iUnion, FG, FN]
  rw [heq]
  have hlevel (m : ℕ) : P.real (FG m ∪ FN m) ≤
      (2 * (2 * (N : ℝ) + 1) ^ d) * meshTailWeight d m := by
    have hG := smallClusters_failure_le_weight P (Good m) R N m ε θ
      (hεG m) (hPBG m) hθ hεθ h3 (hNG m)
    have hN := smallClusters_failure_le_weight P (Nice m) R N m ε θ
      (hεN m) (hPBN m) hθ hεθ h3 (hNN m)
    exact (measureReal_union_le _ _).trans (by dsimp [FG, FN, Measure.real]; linarith)
  change P.real (Regᶜ ∪ ⋃ m ∈ Finset.Ico (M - 1) n, FG m ∪ FN m) ≤ _
  calc _ ≤ P.real Regᶜ + P.real (⋃ m ∈ Finset.Ico (M - 1) n, FG m ∪ FN m) :=
        measureReal_union_le _ _
    _ ≤ 0 + ∑ m ∈ Finset.Ico (M - 1) n, P.real (FG m ∪ FN m) := by
      rw [Measure.real, hReg0, ENNReal.toReal_zero]
      exact add_le_add le_rfl (measureReal_biUnion_finset_le _ _)
    _ ≤ ∑ m ∈ Finset.Ico (M - 1) n,
        (2 * (2 * (N : ℝ) + 1) ^ d) * meshTailWeight d m := by
      rw [zero_add]
      exact Finset.sum_le_sum fun m _ => hlevel m
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have hs : Summable fun m => if M - 1 ≤ m then meshTailWeight d m else 0 :=
        Summable.of_nonneg_of_le (fun m => by split_ifs <;> simp [meshTailWeight_nonneg])
          (fun m => by split_ifs <;> simp [meshTailWeight_nonneg]) (summable_meshTailWeight d)
      have he : ∑ m ∈ Finset.Ico (M - 1) n, meshTailWeight d m =
          ∑ m ∈ Finset.Ico (M - 1) n, if M - 1 ≤ m then meshTailWeight d m else 0 :=
        Finset.sum_congr rfl fun m hm => (if_pos (Finset.mem_Ico.mp hm).1).symm
      rw [he]
      exact hs.sum_le_tsum _ (fun m _ => by split_ifs <;> simp [meshTailWeight_nonneg])

end PositiveQMetric
