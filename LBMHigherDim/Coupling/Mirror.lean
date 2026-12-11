import LBMHigherDim.Coupling.Concat

/-!
# The coordinatewise mirror coupling (blueprint L2, Lemma 5.13; route of LBM-TC's report §3)

For a point `m ∈ ℝ^d` let `T_j(ω) = inf{t : ω_t^j = m_j}` (`coordHitTime j (m j)`). Reflecting coordinate `j` of the path after
`T_j`, successively for `j = 0, …, d−1` (`reflectAll m`), preserves `P_x` (`Coupling/Concat.lean`, the reflection principle;
each `T_j` is unchanged by the earlier reflections). Reflecting the result through `m` (`v ↦ 2m − v`) gives `mirrorPath m`:
`(mirrorPath m ω)_t^j = 2m_j − ω_t^j` for `t < T_j(ω)` and `= ω_t^j` for `t ≥ T_j(ω)`. Hence, with `m = (x+y)/2`:
* `(P_x).map (mirrorPath m) = P_y` (`bm_map_mirrorPath`);
* `mirrorPath m ω t = ω t` for `t ≥ couplingTime m ω = max_j T_j(ω)`, for EVERY path (`mirrorPath_apply_of_le`).
This is Lemma 5.13 with one Brownian motion `B` and `B̄ = mirrorPath m B` (the paper couples two independent ones by
coordinate swaps; the mirror route is the one LBM-TC suggested).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace LBMHigherDim

open BouRabeeGwynne ParameterizedWalk

variable {d : ℕ}

/-! ### Hitting times of coordinate hyperplanes -/

/-- `T(ω) = inf{t ≥ 0 : ω_t^j = a}` (`∞` if the level is never hit). -/
noncomputable def coordHitTime (j : Fin d) (a : ℝ) (ω : BrownianPath d) : ℝ≥0∞ :=
  ⨅ (t : ℝ≥0) (_ : ω t j = a), (t : ℝ≥0∞)

/-- The open set `{v : v_j ≠ a}`; `coordHitTime j a` is its exit time. -/
def offLevel (j : Fin d) (a : ℝ) : Set (Euc d) := {v | v j ≠ a}

theorem isOpen_offLevel (j : Fin d) (a : ℝ) : IsOpen (offLevel j a) :=
  isOpen_ne_fun (by fun_prop) continuous_const

theorem coordHitTime_eq_continuousExitTime (j : Fin d) (a : ℝ) (ω : BrownianPath d) :
    coordHitTime j a ω = continuousExitTime (offLevel j a) 0 ω := by
  unfold coordHitTime continuousExitTime offLevel
  rw [iInf_subtype]
  simp only [zero_add, mem_ofPred_eq, not_not]

theorem coordHitTime_le {j : Fin d} {a : ℝ} {ω : BrownianPath d} {t : ℝ≥0} (h : ω t j = a) :
    coordHitTime j a ω ≤ t :=
  iInf₂_le t h

/-- At a finite hitting time the level is attained (closed level set, continuous path). -/
theorem apply_coordHitTime {j : Fin d} {a : ℝ} {ω : BrownianPath d} (h : coordHitTime j a ω ≠ ⊤) :
    ω (coordHitTime j a ω).toNNReal j = a := by
  rw [coordHitTime_eq_continuousExitTime] at h ⊢
  have := continuousExitTime_not_mem (isOpen_offLevel j a) h
  simpa [offLevel] using this

/-- Before the hitting time the level is not attained. -/
theorem apply_ne_of_lt_coordHitTime {j : Fin d} {a : ℝ} {ω : BrownianPath d} {t : ℝ≥0} (h : (t : ℝ≥0∞) < coordHitTime j a ω) :
    ω t j ≠ a := fun h' => (coordHitTime_le h').not_gt h

theorem coordHitTime_congr {j : Fin d} {a : ℝ} {ω ω' : BrownianPath d} (h : ∀ t, ω' t j = a ↔ ω t j = a) :
    coordHitTime j a ω' = coordHitTime j a ω := by
  unfold coordHitTime
  simp_rw [h]

/-- `T_j` is a stopping time of the natural filtration, hence of `𝓕⁺`. -/
theorem isStoppingTime_coordHitTime (j : Fin d) (a : ℝ) : IsStoppingTime (pathFiltPlus d) (coordHitTime j a) := by
  have h := isStoppingTime_continuousExitTime (isOpen_offLevel j a) (0 : Euc d)
  have heq : coordHitTime j a = continuousExitTime (offLevel j a) (0 : Euc d) := funext (coordHitTime_eq_continuousExitTime j a)
  intro t
  rw [heq]
  exact (Filtration.le_rightCont _ t) _ (h t)

theorem measurable_coordHitTime (j : Fin d) (a : ℝ) : Measurable (coordHitTime (d := d) j a) :=
  (isStoppingTime_coordHitTime j a).measurable'

/-! ### Reflecting the coordinates one at a time -/

/-- One step: reflect coordinate `j` after `T_j` (the hitting time of the level `m_j`). -/
noncomputable def reflectStep (m : Euc d) (j : Fin d) : BrownianPath d → BrownianPath d :=
  concatPath (coordHitTime j (m j)) (reflectCoord j)

theorem measurable_reflectStep (m : Euc d) (j : Fin d) : Measurable (reflectStep m j) :=
  measurable_concatPath (measurable_coordHitTime j (m j)) _

theorem bm_map_reflectStep (x m : Euc d) (j : Fin d) : (bm x).map (reflectStep m j) = bm x :=
  bm_map_concatPath x (isStoppingTime_coordHitTime j (m j)) (isWienerInvariant_reflectCoord j)

/-- The coordinates of one step: coordinate `j` becomes `2m_j − ω^j` after `T_j`, the others are unchanged. -/
theorem reflectStep_apply (m : Euc d) (j : Fin d) (ω : BrownianPath d) (t : ℝ≥0) (k : Fin d) :
    reflectStep m j ω t k = if k = j ∧ coordHitTime j (m j) ω ≤ t then 2 * m j - ω t k else ω t k := by
  unfold reflectStep
  by_cases ht : coordHitTime j (m j) ω ≤ t
  · rw [concatPath_apply_of_le _ ht]
    have hne : coordHitTime j (m j) ω ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top ht
    have hm := apply_coordHitTime hne
    by_cases hk : k = j
    · subst hk
      simp only [PiLp.add_apply, reflectCoord_apply, ite_true, PiLp.sub_apply, ht, and_self, hm]
      ring
    · simp only [PiLp.add_apply, reflectCoord_apply, hk, ite_false, PiLp.sub_apply, false_and]
      ring
  · rw [concatPath_apply_of_ge _ (le_of_lt (not_le.mp ht))]
    simp [ht]

/-- The first `n` reflections (coordinates `0, …, n−1`). -/
noncomputable def reflectUpTo (m : Euc d) : ℕ → BrownianPath d → BrownianPath d
  | 0 => id
  | n + 1 => fun ω => if h : n < d then reflectStep m ⟨n, h⟩ (reflectUpTo m n ω) else reflectUpTo m n ω

theorem measurable_reflectUpTo (m : Euc d) : ∀ n, Measurable (reflectUpTo m n)
  | 0 => measurable_id
  | n + 1 => by
    by_cases h : n < d
    · have : reflectUpTo m (n + 1) = reflectStep m ⟨n, h⟩ ∘ reflectUpTo m n := by
        funext ω; simp [reflectUpTo, h]
      rw [this]; exact (measurable_reflectStep m _).comp (measurable_reflectUpTo m n)
    · have : reflectUpTo m (n + 1) = reflectUpTo m n := by funext ω; simp [reflectUpTo, h]
      rw [this]; exact measurable_reflectUpTo m n

theorem bm_map_reflectUpTo (x m : Euc d) : ∀ n, (bm x).map (reflectUpTo m n) = bm x
  | 0 => Measure.map_id
  | n + 1 => by
    by_cases h : n < d
    · have : reflectUpTo m (n + 1) = reflectStep m ⟨n, h⟩ ∘ reflectUpTo m n := by
        funext ω; simp [reflectUpTo, h]
      rw [this, ← Measure.map_map (measurable_reflectStep m _) (measurable_reflectUpTo m n),
        bm_map_reflectUpTo x m n, bm_map_reflectStep]
    · have : reflectUpTo m (n + 1) = reflectUpTo m n := by funext ω; simp [reflectUpTo, h]
      rw [this]; exact bm_map_reflectUpTo x m n

/-- Coordinates after `n` steps: `2m_k − ω^k` after `T_k` for `k < n`, unchanged otherwise. The hitting times are those of
`ω`, since `2m_k − v = m_k ↔ v = m_k`. -/
theorem reflectUpTo_apply (m : Euc d) (ω : BrownianPath d) :
    ∀ n (t : ℝ≥0) (k : Fin d),
      reflectUpTo m n ω t k = if k.val < n ∧ coordHitTime k (m k) ω ≤ t then 2 * m k - ω t k else ω t k
  | 0, t, k => by simp [reflectUpTo]
  | n + 1, t, k => by
    have ih := reflectUpTo_apply m ω n
    by_cases h : n < d
    · have hT : coordHitTime ⟨n, h⟩ (m ⟨n, h⟩) (reflectUpTo m n ω) = coordHitTime ⟨n, h⟩ (m ⟨n, h⟩) ω := by
        refine coordHitTime_congr fun s => ?_
        rw [ih]
        split_ifs
        · constructor <;> intro h' <;> linarith
        · rfl
      simp only [reflectUpTo, h, dite_true, reflectStep_apply, hT, ih]
      by_cases hk : k = ⟨n, h⟩
      · subst hk
        simp only [lt_irrefl, false_and, ite_false, true_and, Nat.lt_succ_self]
      · have hk' : k.val ≠ n := fun h' => hk (Fin.ext h')
        have hlt : k.val < n + 1 ↔ k.val < n := by omega
        simp only [hk, false_and, ite_false, hlt]
    · have hk : k.val < n + 1 ↔ k.val < n := by have := k.isLt; omega
      simp only [reflectUpTo, h, dite_false, ih, hk]

/-- All `d` reflections. -/
noncomputable def reflectAll (m : Euc d) : BrownianPath d → BrownianPath d := reflectUpTo m d

theorem reflectAll_apply (m : Euc d) (ω : BrownianPath d) (t : ℝ≥0) (k : Fin d) :
    reflectAll m ω t k = if coordHitTime k (m k) ω ≤ t then 2 * m k - ω t k else ω t k := by
  rw [reflectAll, reflectUpTo_apply]
  simp [k.isLt]

/-! ### The mirror path -/

/-- `B̄ = 2m − (reflectAll m B)`: the mirror image of `B` in the hyperplanes `{v_j = m_j}`, coordinate `j` glued to `B^j`
from `T_j` on. -/
noncomputable def mirrorPath (m : Euc d) (ω : BrownianPath d) : BrownianPath d :=
  ContinuousMap.const ℝ≥0 ((2 : ℝ) • m) - reflectAll m ω

theorem mirrorPath_apply (m : Euc d) (ω : BrownianPath d) (t : ℝ≥0) (k : Fin d) :
    mirrorPath m ω t k = if coordHitTime k (m k) ω ≤ t then ω t k else 2 * m k - ω t k := by
  simp only [mirrorPath, ContinuousMap.sub_apply, ContinuousMap.const_apply, PiLp.sub_apply, PiLp.smul_apply,
    smul_eq_mul, reflectAll_apply]
  split_ifs <;> ring

theorem measurable_mirrorPath (m : Euc d) : Measurable (mirrorPath m) :=
  (continuous_const.sub continuous_id).measurable.comp (measurable_reflectUpTo m d)

/-- `(P_z).map (c − ·) = P_{c − z}`. -/
theorem bm_map_const_sub (z c : Euc d) :
    (bm z).map (fun ω => ContinuousMap.const ℝ≥0 c - ω) = bm (c - z) := by
  have hneg := bm_map_mapPath (isWienerInvariant_neg (d := d)) z
  have hsh : (bm (-z)).map (fun ω => ContinuousMap.const ℝ≥0 c + ω) = bm (c - z) := by
    rw [bm, Measure.map_map (measurable_startShift c) (measurable_startShift (-z))]
    congr 1
    funext ω; ext t : 1; simp [sub_eq_add_neg, add_assoc]
  have hfun : (fun ω : BrownianPath d => ContinuousMap.const ℝ≥0 c - ω) =
      (fun ω => ContinuousMap.const ℝ≥0 c + ω) ∘ mapPath (-ContinuousLinearMap.id ℝ (Euc d)) := by
    funext ω; ext t : 1; simp [sub_eq_add_neg]
  rw [hfun, ← Measure.map_map (measurable_startShift c) (measurable_mapPath _), hneg]
  simpa using hsh

/-- **The law of the mirror path**: `(P_x).map (mirrorPath m) = P_{2m − x}`; with `m = (x+y)/2` this is `P_y`. -/
theorem bm_map_mirrorPath (x m : Euc d) : (bm x).map (mirrorPath m) = bm ((2 : ℝ) • m - x) := by
  have h1 : mirrorPath m = (fun ω => ContinuousMap.const ℝ≥0 ((2 : ℝ) • m) - ω) ∘ reflectUpTo m d := rfl
  have hc : Measurable fun ω : BrownianPath d => ContinuousMap.const ℝ≥0 ((2 : ℝ) • m) - ω :=
    (continuous_const.sub continuous_id).measurable
  rw [h1, ← Measure.map_map hc (measurable_reflectUpTo m d),
    bm_map_reflectUpTo, bm_map_const_sub]

/-- The coupling time `max_j T_j`. -/
noncomputable def couplingTime (m : Euc d) (ω : BrownianPath d) : ℝ≥0∞ := ⨆ j, coordHitTime j (m j) ω

theorem measurable_couplingTime (m : Euc d) : Measurable (couplingTime m) :=
  Measurable.iSup fun j => measurable_coordHitTime j (m j)

/-- The coupling time is an `𝓕⁺`-stopping time. -/
theorem isStoppingTime_couplingTime (m : Euc d) : IsStoppingTime (pathFiltPlus d) (couplingTime m) := by
  intro t
  have : {ω : BrownianPath d | couplingTime m ω ≤ t} = ⋂ j, {ω | coordHitTime j (m j) ω ≤ t} := by
    ext ω; simp [couplingTime, iSup_le_iff]
  change MeasurableSet[pathFiltPlus d t] {ω : BrownianPath d | couplingTime m ω ≤ t}
  rw [this]
  exact MeasurableSet.iInter fun j => isStoppingTime_coordHitTime j (m j) t

/-- **Coupling**: from the coupling time on, the mirror path is the path itself (for every path). -/
theorem mirrorPath_apply_of_le (m : Euc d) {ω : BrownianPath d} {t : ℝ≥0} (h : couplingTime m ω ≤ t) :
    mirrorPath m ω t = ω t := by
  ext k
  simp only [mirrorPath_apply, (le_iSup (fun j => coordHitTime j (m j) ω) k).trans h, ite_true]

theorem two_smul_midpoint_sub (x y : Euc d) : (2 : ℝ) • ((1 / 2 : ℝ) • (x + y)) - x = y := by
  rw [smul_smul]; norm_num

end LBMHigherDim
