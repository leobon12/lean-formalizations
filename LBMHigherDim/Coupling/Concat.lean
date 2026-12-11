import LBMHigherDim.Coupling.Invariance

/-!
# The reflection principle at a stopping time (blueprint L2, Lemma 5.13, "Concatenation")

For an `𝓕⁺`-stopping time `τ` and a Wiener-invariant linear map `U` (`Coupling/Invariance.lean`), the path
`Z'_t = Z_{t∧τ} + U(Z_t − Z_{t∧τ})` (`U` applied to the increments after `τ`; `Z' = Z` if `τ = ∞`) has the law of `Z`, under
the Wiener law and under every `P_x`. With `U` the reflection in a coordinate hyperplane this is the reflection principle.

Route: LBM-BM's `wiener_map_hist_shift` (the law of (history up to `τ`, increments after `τ`) on `{τ < ∞}` is a product with
the Wiener law as second factor); the path is a measurable gluing of the two, and `U` preserves the second factor.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace LBMHigherDim

open BouRabeeGwynne

variable {d : ℕ}

/-- `t ∧ τ` as a time in `ℝ≥0` (`= t` if `τ = ∞`). -/
noncomputable def stopAtTime (τ : ℝ≥0∞) (t : ℝ≥0) : ℝ≥0 := (min (t : ℝ≥0∞) τ).toNNReal

theorem stopAtTime_top (t : ℝ≥0) : stopAtTime ⊤ t = t := by simp [stopAtTime]

theorem stopAtTime_coe (s t : ℝ≥0) : stopAtTime (s : ℝ≥0∞) t = min t s := by
  simp [stopAtTime, ← ENNReal.coe_min]

theorem stopAtTime_of_ne_top {τ : ℝ≥0∞} (hτ : τ ≠ ⊤) (t : ℝ≥0) : stopAtTime τ t = min t τ.toNNReal := by
  lift τ to ℝ≥0 using hτ
  rw [stopAtTime_coe, ENNReal.toNNReal_coe]

theorem continuous_stopAtTime (τ : ℝ≥0∞) : Continuous (stopAtTime τ) := by
  rcases eq_or_ne τ ⊤ with h | h
  · have : stopAtTime τ = id := by funext t; rw [h, stopAtTime_top]; rfl
    rw [this]; exact continuous_id
  · have : stopAtTime τ = fun t => min t τ.toNNReal := funext (stopAtTime_of_ne_top h)
    rw [this]; exact continuous_id.min continuous_const

theorem measurable_stopAtTime {Ω : Type*} [MeasurableSpace Ω] {τ : Ω → ℝ≥0∞} (hτ : Measurable τ) (t : ℝ≥0) :
    Measurable fun ω => stopAtTime (τ ω) t :=
  ENNReal.measurable_toNNReal.comp (measurable_const.min hτ)

/-- The concatenation `t ↦ h_t + w_{(t − s)₊}`. -/
def gluePath (h : BrownianPath d) (s : ℝ≥0) (w : BrownianPath d) : BrownianPath d :=
  ⟨fun t => h t + w (t - s), h.continuous.add (w.continuous.comp (continuous_id.sub continuous_const))⟩

@[simp] theorem gluePath_apply (h : BrownianPath d) (s : ℝ≥0) (w : BrownianPath d) (t : ℝ≥0) :
    gluePath h s w t = h t + w (t - s) := rfl

theorem measurable_gluePath :
    Measurable fun p : (BrownianPath d × ℝ≥0) × BrownianPath d => gluePath p.1.1 p.1.2 p.2 := by
  refine ContinuousMap.measurable_iff_eval.mpr fun t => ?_
  have heval : Measurable (fun p : BrownianPath d × ℝ≥0 => p.1 p.2) := by fun_prop
  have h1 : Measurable fun p : (BrownianPath d × ℝ≥0) × BrownianPath d => p.1.1 t :=
    (continuous_eval_const t).measurable.comp (measurable_fst.comp measurable_fst)
  have h2 : Measurable fun p : (BrownianPath d × ℝ≥0) × BrownianPath d => p.2 (t - p.1.2) :=
    heval.comp (measurable_snd.prodMk (measurable_const.sub (measurable_snd.comp measurable_fst)))
  exact h1.add h2

/-- The path stopped at `τ`: `t ↦ ω_{t∧τ}`. -/
noncomputable def stoppedPath (τ : BrownianPath d → ℝ≥0∞) (ω : BrownianPath d) : BrownianPath d :=
  ⟨fun t => ω (stopAtTime (τ ω) t), ω.continuous.comp (continuous_stopAtTime _)⟩

@[simp] theorem stoppedPath_apply (τ : BrownianPath d → ℝ≥0∞) (ω : BrownianPath d) (t : ℝ≥0) :
    stoppedPath τ ω t = ω (stopAtTime (τ ω) t) := rfl

/-- `Z'_t = Z_{t∧τ} + U(Z_t − Z_{t∧τ})`: `U` applied to the increments of `ω` after `τ` (`Z' = Z` if `τ = ∞`). -/
noncomputable def concatPath (τ : BrownianPath d → ℝ≥0∞) (U : Euc d →L[ℝ] Euc d) (ω : BrownianPath d) :
    BrownianPath d :=
  ⟨fun t => ω (stopAtTime (τ ω) t) + U (ω t - ω (stopAtTime (τ ω) t)),
    (ω.continuous.comp (continuous_stopAtTime _)).add
      (U.continuous.comp (ω.continuous.sub (ω.continuous.comp (continuous_stopAtTime _))))⟩

@[simp] theorem concatPath_apply (τ : BrownianPath d → ℝ≥0∞) (U : Euc d →L[ℝ] Euc d) (ω : BrownianPath d)
    (t : ℝ≥0) : concatPath τ U ω t = ω (stopAtTime (τ ω) t) + U (ω t - ω (stopAtTime (τ ω) t)) := rfl

theorem concatPath_of_eq_top {τ : BrownianPath d → ℝ≥0∞} (U : Euc d →L[ℝ] Euc d) {ω : BrownianPath d}
    (h : τ ω = ⊤) : concatPath τ U ω = ω := by
  ext t : 1; simp [h, stopAtTime_top]

/-- After `τ`, the increments of `concatPath` are the `U`-images of those of `ω`. -/
theorem concatPath_apply_of_le {τ : BrownianPath d → ℝ≥0∞} (U : Euc d →L[ℝ] Euc d) {ω : BrownianPath d}
    {t : ℝ≥0} (ht : τ ω ≤ t) : concatPath τ U ω t = ω (τ ω).toNNReal + U (ω t - ω (τ ω).toNNReal) := by
  have hne : τ ω ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top ht
  have hle : (τ ω).toNNReal ≤ t := by
    rw [← ENNReal.coe_le_coe, ENNReal.coe_toNNReal hne]; exact ht
  rw [concatPath_apply, stopAtTime_of_ne_top hne, min_eq_right hle]

/-- Before `τ`, `concatPath` is `ω`. -/
theorem concatPath_apply_of_ge {τ : BrownianPath d → ℝ≥0∞} (U : Euc d →L[ℝ] Euc d) {ω : BrownianPath d}
    {t : ℝ≥0} (ht : (t : ℝ≥0∞) ≤ τ ω) : concatPath τ U ω t = ω t := by
  have : stopAtTime (τ ω) t = t := by simp [stopAtTime, min_eq_left ht]
  rw [concatPath_apply, this, sub_self, map_zero, add_zero]

theorem measurable_concatPath {τ : BrownianPath d → ℝ≥0∞} (hτ : Measurable τ) (U : Euc d →L[ℝ] Euc d) :
    Measurable (concatPath τ U) := by
  refine ContinuousMap.measurable_iff_eval.mpr fun t => ?_
  have heval : Measurable (fun p : BrownianPath d × ℝ≥0 => p.1 p.2) := by fun_prop
  have h1 : Measurable fun ω : BrownianPath d => ω (stopAtTime (τ ω) t) :=
    heval.comp (measurable_id.prodMk (measurable_stopAtTime hτ t))
  have h2 : Measurable fun ω : BrownianPath d => ω t := (continuous_eval_const t).measurable
  exact h1.add (U.continuous.measurable.comp (h2.sub h1))

/-- Measurability of a path-valued map for an arbitrary `σ`-algebra on the source, from its evaluations. -/
theorem measurable_path_of_eval {Ω : Type*} (m : MeasurableSpace Ω) {g : Ω → BrownianPath d}
    (h : ∀ t, Measurable[m] fun ω => g ω t) : Measurable[m] g := by
  let _ := m
  exact ContinuousMap.measurable_iff_eval.mpr h

/-- The stopped path is `𝓕⁺_τ`-measurable. -/
theorem measurable_stoppedPath {τ : BrownianPath d → ℝ≥0∞} (hτ : IsStoppingTime (pathFiltPlus d) τ) :
    Measurable[hτ.measurableSpace] (stoppedPath τ) := by
  refine measurable_path_of_eval hτ.measurableSpace fun t => ?_
  have hmin := hτ.min_const t
  have h1 := measurable_stoppedValue_path hmin
  have h2 : (fun ω : BrownianPath d => stoppedPath τ ω t) =
      stoppedValue (fun (s : ℝ≥0) (ω : BrownianPath d) => ω s) fun ω => min (τ ω) (t : WithTop ℝ≥0) := by
    funext ω
    have hne : min (τ ω) (t : ℝ≥0∞) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top (min_le_right _ _)
    unfold stoppedValue
    rw [stoppedPath_apply, stopAtTime, min_comm]
    exact congrArg ω (untopA_eq_toNNReal hne).symm
  rw [h2]
  exact h1.mono (hmin.measurableSpace_mono hτ fun ω => min_le_left _ _) le_rfl

/-- `ω_{s+(t−s)₊} − ω_s = ω_t − ω_{t∧s}`. -/
theorem sub_eq_shift_tsub (ω : BrownianPath d) (s t : ℝ≥0) :
    ω (s + (t - s)) - ω s = ω t - ω (min t s) := by
  rcases le_total t s with h | h
  · rw [tsub_eq_zero_of_le h, add_zero, min_eq_left h, sub_self, sub_self]
  · rw [add_tsub_cancel_of_le h, min_eq_right h]

/-- **Reflection principle / concatenation at a stopping time** (blueprint L2, Lemma 5.13, first step): for an
`𝓕⁺`-stopping time `τ` and a Wiener-invariant `U`, `Z_{·∧τ} + U(Z − Z_{·∧τ})` has the Wiener law. -/
theorem wiener_map_concatPath {τ : BrownianPath d → ℝ≥0∞} (hτ : IsStoppingTime (pathFiltPlus d) τ)
    {U : Euc d →L[ℝ] Euc d} (hU : IsWienerInvariant U) :
    (euclideanWienerLaw d).map (concatPath τ U) = euclideanWienerLaw d := by
  set W := euclideanWienerLaw d
  have hτm : Measurable τ := hτ.measurable'
  set S : Set (BrownianPath d) := {ω | τ ω < ⊤} with hSdef
  have hS : MeasurableSet S := measurableSet_lt hτm measurable_const
  set hist : BrownianPath d → BrownianPath d × ℝ≥0 := fun ω => (stoppedPath τ ω, (τ ω).toNNReal) with hhistdef
  have hhist : Measurable[hτ.measurableSpace] hist :=
    (measurable_stoppedPath hτ).prodMk (ENNReal.measurable_toNNReal.comp hτ.measurable)
  have hhist' : Measurable hist := hhist.mono hτ.measurableSpace_le le_rfl
  set J : BrownianPath d → (BrownianPath d × ℝ≥0) × BrownianPath d :=
    fun ω => (hist ω, shiftedBrownianPath (τ ω).toNNReal ω) with hJdef
  have hJm : Measurable J := hhist'.prodMk (measurable_shift_toNNReal hτm)
  have hJ : (W.restrict S).map J = ((W.restrict S).map hist).prod W := wiener_map_hist_shift hτ hhist
  set G : (BrownianPath d × ℝ≥0) × BrownianPath d → BrownianPath d := fun p => gluePath p.1.1 p.1.2 p.2 with hGdef
  have hG : Measurable G := measurable_gluePath
  set V : (BrownianPath d × ℝ≥0) × BrownianPath d → (BrownianPath d × ℝ≥0) × BrownianPath d :=
    Prod.map id (mapPath U) with hVdef
  have hV : Measurable V := measurable_id.prodMap (measurable_mapPath U)
  have hid : ∀ ω ∈ S, G (J ω) = ω := by
    intro ω hω
    have hne : τ ω ≠ ⊤ := hω.ne
    ext t : 1
    simp only [hGdef, hJdef, hhistdef, gluePath_apply, stoppedPath_apply, stopAtTime_of_ne_top hne]
    change ω (min t (τ ω).toNNReal) + (ω ((τ ω).toNNReal + (t - (τ ω).toNNReal)) - ω (τ ω).toNNReal) = ω t
    rw [sub_eq_shift_tsub]; abel
  have hcat : ∀ ω ∈ S, G (V (J ω)) = concatPath τ U ω := by
    intro ω hω
    have hne : τ ω ≠ ⊤ := hω.ne
    ext t : 1
    simp only [hGdef, hJdef, hhistdef, hVdef, Prod.map, id, gluePath_apply, stoppedPath_apply, mapPath_apply,
      concatPath_apply, stopAtTime_of_ne_top hne]
    change ω (min t (τ ω).toNNReal) + U (ω ((τ ω).toNNReal + (t - (τ ω).toNNReal)) - ω (τ ω).toNNReal) = _
    rw [sub_eq_shift_tsub]
  have hSmap : (W.restrict S).map (concatPath τ U) = W.restrict S := by
    calc (W.restrict S).map (concatPath τ U) = (W.restrict S).map (G ∘ V ∘ J) :=
          Measure.map_congr ((ae_restrict_iff' hS).mpr (Eventually.of_forall fun ω hω => (hcat ω hω).symm))
      _ = (((W.restrict S).map J).map V).map G := by
          rw [Measure.map_map hV hJm, Measure.map_map hG (hV.comp hJm)]
      _ = (((W.restrict S).map hist).prod W).map G := by
          rw [hJ, hVdef, ← Measure.map_prod_map _ _ measurable_id (measurable_mapPath U), Measure.map_id]
          rw [show W.map (mapPath U) = W from hU]
      _ = (W.restrict S).map (G ∘ J) := by rw [← hJ, Measure.map_map hG hJm]
      _ = (W.restrict S).map id :=
          Measure.map_congr ((ae_restrict_iff' hS).mpr (Eventually.of_forall fun ω hω => hid ω hω))
      _ = W.restrict S := Measure.map_id
  have hScmap : (W.restrict Sᶜ).map (concatPath τ U) = W.restrict Sᶜ := by
    conv_rhs => rw [← Measure.map_id (μ := W.restrict Sᶜ)]
    refine Measure.map_congr ((ae_restrict_iff' hS.compl).mpr (Eventually.of_forall fun ω hω => ?_))
    exact concatPath_of_eq_top U (not_lt_top_iff.mp hω)
  have hCm := measurable_concatPath hτm U
  rw [← Measure.restrict_add_restrict_compl (μ := W) hS, Measure.map_add _ _ hCm, hSmap, hScmap]

/-- **Reflection principle / concatenation at a stopping time**, from every start: `(P_x).map (concatPath τ U) = P_x`. -/
theorem bm_map_concatPath (x : Euc d) {τ : BrownianPath d → ℝ≥0∞} (hτ : IsStoppingTime (pathFiltPlus d) τ)
    {U : Euc d →L[ℝ] Euc d} (hU : IsWienerInvariant U) : (bm x).map (concatPath τ U) = bm x := by
  have hτ' := isStoppingTime_comp_pathFrom hτ x
  have hcomm : concatPath τ U ∘ GMCTilings.pathFrom x =
      GMCTilings.pathFrom x ∘ concatPath (fun w => τ (GMCTilings.pathFrom x w)) U := by
    funext w; ext t : 1
    simp only [Function.comp_apply, concatPath_apply, GMCTilings.pathFrom_apply, add_sub_add_left_eq_sub, add_assoc]
  rw [bm_eq_map_pathFrom' x, Measure.map_map (measurable_concatPath hτ.measurable' U)
    (GMCTilings.measurable_pathFrom x), hcomm,
    ← Measure.map_map (GMCTilings.measurable_pathFrom x) (measurable_concatPath hτ'.measurable' U),
    wiener_map_concatPath hτ' hU]

end LBMHigherDim
