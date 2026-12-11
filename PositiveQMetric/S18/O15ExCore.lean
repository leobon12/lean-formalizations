import PositiveQMetric.S15.CoreExcessProps

/-!
# O15-Ex, part 1: comparison of intrinsic local cores (deterministic)

The chain event `t18ExChainD` of field 4 uses the annular core excess with the internal metric of
the annulus box itself (`localRho (D h) (annulusBox …)`), while S15's chain data
(`S15.AnnularDenseDataInput`) dominates the cores on some metric buffer `U ⊇ annulusBox` that the
data does not name. Here:

* `o15ex_internal_le_csi`: a `localRho D U`-Lipschitz map of the unit interval into `K` is a path of
  `D`-length at most its speed **inside `D.pt '' K`** (the proof of
  `S15.internal_le_constrainedSpeedInf`, with the path's trace kept in `K`; no relation between `K`
  and `U` is needed);
* `o15ex_csi_le`: hence the speed formula of the internal metric of `K` is below the speed formula of
  the internal metric of any `U`;
* **`o15ex_core_le`**: for `K ⊆ U` and `ε' ≤ ε`, the core excess of `K` in its own internal metric
  at `ε` is at most the core excess of `K` in the internal metric of `U` at `ε'` (pointwise, every
  normalization `s`). The admissible pairs only grow, the constrained distance only grows and the
  subtracted lengths only shrink;
* **`o15ex_core_unit`**: the normalization only scales: `ofReal s * core_s = core_1` for `s > 0`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal
open LQGMetric.MetricGeometry

namespace PositiveQMetric.S15

variable {d : ℕ}

/-- A `localRho D U`-Lipschitz map of the unit interval into `K` is a path of `D`-length at most
its speed inside `D.pt '' K`. -/
theorem o15ex_internal_le_csi (D : ExtMetric (Space d)) (K U : Set (Space d)) (x y : Space d) :
    internalEDist (D.pt '' K) (D.pt x) (D.pt y) ≤
      Appendix.constrainedSpeedInf (localRho D U) K x y := by
  unfold Appendix.constrainedSpeedInf
  refine le_iInf fun c => le_iInf fun P => le_iInf fun h0 => le_iInf fun h1 => le_iInf fun hP => ?_
  have hlip : LipschitzWith c (fun t => D.pt (P t)) := fun s t =>
    (le_localRho D U _ _).trans (hP s t)
  let γ : Path (D.pt x) (D.pt y) :=
    { toFun := fun t => D.pt (P t)
      continuous_toFun := hlip.continuous
      source' := by simp [h0]
      target' := by simp [h1] }
  refine (internalEDist_le_pathLength (Y := D.pt '' K) γ
    fun t => ⟨(P t : Space d), (P t).2, rfl⟩).trans ?_
  have hext : LipschitzOnWith c γ.extend (Icc (0 : ℝ) 1) := by
    intro s hs t ht
    rw [γ.extend_apply hs, γ.extend_apply ht]
    exact hlip ⟨s, hs⟩ ⟨t, ht⟩
  have hvar := hext.comp_eVariationOn_le (g := id) (s := Icc (0 : ℝ) 1) (fun _ h => h)
  simpa only [pathLength, curveLength, Function.comp_id, eVariationOn_id_Icc,
    sub_zero, ENNReal.ofReal_one, mul_one] using hvar

/-- The speed formula of the internal metric of `K` is below that of any `U`. -/
theorem o15ex_csi_le (D : ExtMetric (Space d)) (K U : Set (Space d)) (x y : Space d) :
    Appendix.constrainedSpeedInf (localRho D K) K x y ≤
      Appendix.constrainedSpeedInf (localRho D U) K x y :=
  (constrainedSpeedInf_le_internal D (subset_refl K) x y).trans (o15ex_internal_le_csi D K U x y)

/-- The internal metric of a larger set is smaller. -/
theorem o15ex_localRho_anti (D : ExtMetric (Space d)) {K U : Set (Space d)} (hKU : K ⊆ U)
    (x y : Space d) : localRho D U x y ≤ localRho D K x y :=
  internalEDist_anti (image_mono hKU) _ _

/-- **Core comparison.** For `K ⊆ U` and `ε' ≤ ε`, the core excess of `K` in its own internal metric
at `ε` is at most the core excess of `K` in the internal metric of `U` at `ε'`. -/
theorem o15ex_core_le (D : ExtMetric (Space d)) {K U : Set (Space d)} (hKU : K ⊆ U)
    (hole outer : Set (Space d)) {ε ε' : ℝ} (hεε' : ε' ≤ ε) (s : ℝ) :
    localCoreExcess (localRho D K) K hole outer ε s ≤
      localCoreExcess (localRho D U) K hole outer ε' s := by
  unfold localCoreExcess
  refine iSup₂_le fun x hx => ?_
  have hlip : ∀ (M : ℕ) (P : CurveCode d), IsLipCode (localRho D K) M P →
      IsLipCode (localRho D U) M P :=
    fun M P hl s t => (o15ex_localRho_anti D hKU _ _).trans (hl s t)
  have hx' : AdmissiblePair (localRho D U) K hole outer x :=
    ⟨hx.1, hx.2.1, hlip _ _ hx.2.2.1, hlip _ _ hx.2.2.2⟩
  refine le_trans ?_ (le_iSup₂_of_le x hx' le_rfl)
  unfold coreExcessValue
  refine ENNReal.div_le_div_right (tsub_le_tsub ?_ ?_) _
  · unfold codeSetDist
    exact iInf_mono fun uv => o15ex_csi_le D K U _ _
  · have hlen : ∀ P : CurveCode d, codeLen (localRho D U) P ≤ codeLen (localRho D K) P :=
      fun P => HigherDimLQGMetric.curveLengthWith_mono fun u v _ _ _ =>
        o15ex_localRho_anti D hKU _ _
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal hεε') (add_le_add (hlen _) (hlen _))

/-- **Change of normalization.** For `s > 0`, `ofReal s * core_s = core_1`. -/
theorem o15ex_core_unit (ρ : Space d → Space d → ℝ≥0∞) (K hole outer : Set (Space d)) (ε : ℝ)
    {s : ℝ} (hs : 0 < s) :
    ENNReal.ofReal s * localCoreExcess ρ K hole outer ε s = localCoreExcess ρ K hole outer ε 1 := by
  unfold localCoreExcess
  rw [ENNReal.mul_iSup]
  refine iSup_congr fun x => ?_
  rw [ENNReal.mul_iSup]
  refine iSup_congr fun _ => ?_
  unfold coreExcessValue
  rw [ENNReal.ofReal_one, div_one]
  exact ENNReal.mul_div_cancel (ENNReal.ofReal_pos.mpr hs).ne' ENNReal.ofReal_ne_top

/-- The core excess is antitone in the excess parameter. -/
theorem o15ex_core_anti_eps (ρ : Space d → Space d → ℝ≥0∞) (K hole outer : Set (Space d))
    {ε ε' : ℝ} (hεε' : ε' ≤ ε) (s : ℝ) :
    localCoreExcess ρ K hole outer ε s ≤ localCoreExcess ρ K hole outer ε' s := by
  unfold localCoreExcess
  refine iSup₂_mono fun x _ => ?_
  unfold coreExcessValue
  exact ENNReal.div_le_div_right (tsub_le_tsub le_rfl
    (mul_le_mul' (ENNReal.ofReal_le_ofReal hεε') le_rfl)) _

end PositiveQMetric.S15

end

#print axioms PositiveQMetric.S15.o15ex_internal_le_csi
#print axioms PositiveQMetric.S15.o15ex_csi_le
#print axioms PositiveQMetric.S15.o15ex_localRho_anti
#print axioms PositiveQMetric.S15.o15ex_core_le
#print axioms PositiveQMetric.S15.o15ex_core_unit
#print axioms PositiveQMetric.S15.o15ex_core_anti_eps
