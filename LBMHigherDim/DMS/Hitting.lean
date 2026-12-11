import LBMHigherDim.DMS.RealWiener

/-!
# First entrance times into closed half-lines after a stopping time (block DMS)

Blueprint L5B, proof of Lemma L5B.7 ("Stopping times"): for a continuous adapted process `V` and a stopping time `S`,
`inf{u ≥ S : V_u ≤ c}` is a stopping time of the natural filtration. The proof writes
`{T ≤ t} = ⋂ₙ ⋃_{r ∈ ℚ, r ≤ t} {S ≤ r} ∩ {V_r < c + 1/(n+1)}` (`r` also `= t`), by continuity and compactness of `[S, t]`.

* `hitLeAfter V c S w = inf{u ≥ S(w) : V(w)_u ≤ c}` (`∞` if none);
* `hitLeAfter_spec`: at a finite value the level is attained and `S ≤ T`; `lt_of_lt_hitLeAfter`: before it, `V > c`;
* `isStoppingTime_hitLeAfter`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace LBMHigherDim
namespace DMS

/-- A path-valued map is adapted to the natural filtration of the real path. -/
def IsAdaptedPath (V : C(ℝ≥0, ℝ) → C(ℝ≥0, ℝ)) : Prop := ∀ u : ℝ≥0, Measurable[realFilt u] fun w => V w u

/-- `inf{u ≥ S(w) : V(w)_u ≤ c}`, `∞` if there is no such `u`. -/
noncomputable def hitLeAfter (V : C(ℝ≥0, ℝ) → C(ℝ≥0, ℝ)) (c : ℝ) (S : C(ℝ≥0, ℝ) → ℝ≥0∞) (w : C(ℝ≥0, ℝ)) : ℝ≥0∞ :=
  ⨅ (u : ℝ≥0) (_ : S w ≤ u) (_ : V w u ≤ c), (u : ℝ≥0∞)

variable {V : C(ℝ≥0, ℝ) → C(ℝ≥0, ℝ)} {c : ℝ} {S : C(ℝ≥0, ℝ) → ℝ≥0∞} {w : C(ℝ≥0, ℝ)}

theorem hitLeAfter_le {u : ℝ≥0} (hS : S w ≤ u) (hV : V w u ≤ c) : hitLeAfter V c S w ≤ u :=
  iInf₂_le_of_le u hS (iInf_le_of_le hV le_rfl)

theorem le_hitLeAfter : S w ≤ hitLeAfter V c S w :=
  le_iInf₂ fun _ hu => le_iInf fun _ => hu

/-- Before the entrance time (and after `S`) the process is above the level. -/
theorem lt_of_lt_hitLeAfter {u : ℝ≥0} (hS : S w ≤ u) (hu : (u : ℝ≥0∞) < hitLeAfter V c S w) : c < V w u := by
  by_contra h
  exact (hitLeAfter_le hS (not_lt.1 h)).not_gt hu

/-- At a finite entrance time the level is attained (closed set, continuous path). -/
theorem hitLeAfter_spec (h : hitLeAfter V c S w ≠ ⊤) :
    S w ≤ (hitLeAfter V c S w).toNNReal ∧ V w (hitLeAfter V c S w).toNNReal ≤ c := by
  set A : Set ℝ≥0 := {u | S w ≤ u ∧ V w u ≤ c} with hA
  have hcl : IsClosed A := by
    refine IsClosed.inter ?_ (isClosed_le (V w).continuous continuous_const)
    exact isClosed_le continuous_const ENNReal.continuous_coe
  have heq : hitLeAfter V c S w = ⨅ u ∈ A, (u : ℝ≥0∞) := by
    unfold hitLeAfter
    refine le_antisymm (le_iInf₂ fun u hu => iInf₂_le_of_le u hu.1 (iInf_le_of_le hu.2 le_rfl))
      (le_iInf₂ fun u h1 => le_iInf fun h2 => iInf₂_le u ⟨h1, h2⟩)
  have hne : A.Nonempty := by
    by_contra hne
    rw [not_nonempty_iff_eq_empty] at hne
    apply h
    rw [heq, hne]
    simp
  have hmem : sInf A ∈ A := hcl.csInf_mem hne (OrderBot.bddBelow A)
  have hval : hitLeAfter V c S w = ((sInf A : ℝ≥0) : ℝ≥0∞) := by
    rw [heq, ENNReal.coe_sInf hne]
  rw [hval, ENNReal.toNNReal_coe]
  exact hmem

theorem hitLeAfter_lt_top_iff : hitLeAfter V c S w < ⊤ ↔ ∃ u : ℝ≥0, S w ≤ u ∧ V w u ≤ c := by
  constructor
  · intro h
    exact ⟨_, hitLeAfter_spec h.ne⟩
  · rintro ⟨u, h1, h2⟩
    exact lt_of_le_of_lt (hitLeAfter_le h1 h2) ENNReal.coe_lt_top

/-- The characterization behind the stopping-time property. -/
theorem hitLeAfter_le_iff (t : ℝ≥0) :
    hitLeAfter V c S w ≤ t ↔
      ∀ n : ℕ, ∃ q : ℚ, S w ≤ (min ((q : ℝ).toNNReal) t : ℝ≥0) ∧ V w (min (q : ℝ).toNNReal t) < c + 1 / ((n : ℝ) + 1) := by
  constructor
  · intro ht n
    have hne : hitLeAfter V c S w ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top ht
    obtain ⟨hS, hV⟩ := hitLeAfter_spec hne
    set u := (hitLeAfter V c S w).toNNReal with hu
    have hut : u ≤ t := by
      rw [hu, ← ENNReal.coe_le_coe, ENNReal.coe_toNNReal hne]; exact ht
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    rcases eq_or_lt_of_le hut with hEq | hlt
    · obtain ⟨q, hq⟩ := exists_rat_gt (t : ℝ)
      have hmin : min (q : ℝ).toNNReal t = t := min_eq_right (by
        rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (by linarith [t.2])]; linarith)
      refine ⟨q, ?_, ?_⟩
      · rw [hmin, ← hEq]; exact hS
      · rw [hmin, ← hEq]; linarith
    · have hev : ∀ᶠ v in 𝓝 u, V w v < c + 1 / ((n : ℝ) + 1) :=
        (V w).continuous.continuousAt.eventually (gt_mem_nhds (by linarith))
      obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hev
      have hlt' : (u : ℝ) < min ((u : ℝ) + δ) (t : ℝ) := lt_min (by linarith) (by exact_mod_cast hlt)
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlt'
      have hq0 : (0 : ℝ) ≤ q := le_trans u.2 hq1.le
      have hqt : (q : ℝ).toNNReal ≤ t := by
        rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hq0]; exact (lt_of_lt_of_le hq2 (min_le_right _ _)).le
      have hmin : min (q : ℝ).toNNReal t = (q : ℝ).toNNReal := min_eq_left hqt
      refine ⟨q, ?_, ?_⟩
      · rw [hmin]
        refine le_trans hS ?_
        exact_mod_cast (show u ≤ (q : ℝ).toNNReal by
          rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hq0]; exact hq1.le)
      · rw [hmin]
        refine hball ?_
        rw [NNReal.dist_eq, Real.coe_toNNReal _ hq0, abs_of_pos (by linarith)]
        linarith [min_le_left ((u : ℝ) + δ) (t : ℝ)]
  · intro h
    obtain ⟨q0, hq0, -⟩ := h 0
    have hSt : S w ≤ t := le_trans hq0 (by exact_mod_cast min_le_right _ _)
    have hSne : S w ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top hSt
    set s0 := (S w).toNNReal with hs0
    have hs0t : s0 ≤ t := by rw [hs0, ← ENNReal.coe_le_coe, ENNReal.coe_toNNReal hSne]; exact hSt
    obtain ⟨u, hu, hmin⟩ := (isCompact_Icc (a := s0) (b := t)).exists_isMinOn (nonempty_Icc.2 hs0t)
      (V w).continuous.continuousOn
    have hle : V w u ≤ c := by
      refine le_of_forall_pos_lt_add fun ε hε => ?_
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
      obtain ⟨q, hqS, hqV⟩ := h n
      have hmem : min (q : ℝ).toNNReal t ∈ Icc s0 t := by
        refine ⟨?_, min_le_right _ _⟩
        rw [hs0, ← ENNReal.coe_le_coe, ENNReal.coe_toNNReal hSne]; exact hqS
      have := hmin hmem
      simp only [mem_ofPred_eq] at this
      linarith
    have hSu : S w ≤ u := by
      rw [← ENNReal.coe_toNNReal hSne]; exact_mod_cast hu.1
    exact le_trans (hitLeAfter_le hSu hle) (by exact_mod_cast hu.2)

/-- **The entrance time into `{V ≤ c}` after a stopping time is a stopping time** (blueprint L5B, proof of Lemma L5B.7). -/
theorem isStoppingTime_hitLeAfter (hV : IsAdaptedPath V) (c : ℝ) (hS : IsStoppingTime realFilt S) :
    IsStoppingTime realFilt (hitLeAfter V c S) := by
  intro t
  have e : {w | hitLeAfter V c S w ≤ t} = ⋂ n : ℕ, ⋃ q : ℚ,
      ({w | S w ≤ (min ((q : ℝ).toNNReal) t : ℝ≥0)} ∩ {w | V w (min (q : ℝ).toNNReal t) < c + 1 / ((n : ℝ) + 1)}) := by
    ext w
    simp only [mem_ofPred_eq, mem_iInter, mem_iUnion, mem_inter_iff]
    exact hitLeAfter_le_iff t
  change MeasurableSet[realFilt t] {w | hitLeAfter V c S w ≤ t}
  rw [e]
  refine MeasurableSet.iInter fun n => MeasurableSet.iUnion fun q => ?_
  have hr : min (q : ℝ).toNNReal t ≤ t := min_le_right _ _
  refine MeasurableSet.inter ?_ ?_
  · exact realFilt.mono hr _ (hS.measurableSet_le _)
  · exact realFilt.mono hr _ (measurableSet_lt (hV _) measurable_const)

/-- If the process starts strictly above the level, the level is attained exactly at a finite entrance time. -/
theorem hitLeAfter_eq_of_lt (h : hitLeAfter V c S w ≠ ⊤) (hS : S w ≠ ⊤) (hstart : c < V w (S w).toNNReal) :
    V w (hitLeAfter V c S w).toNNReal = c := by
  obtain ⟨hSle, hle⟩ := hitLeAfter_spec h
  set u := (hitLeAfter V c S w).toNNReal with hu
  set s0 := (S w).toNNReal with hs0
  have hs0u : s0 ≤ u := by rw [hs0, ← ENNReal.coe_le_coe, ENNReal.coe_toNNReal hS]; exact hSle
  have hne : s0 ≠ u := fun heq => by rw [← heq] at hle; linarith
  have hlt : s0 < u := lt_of_le_of_ne hs0u hne
  refine le_antisymm hle (not_lt.1 fun hlt' => ?_)
  have hev : ∀ᶠ v in 𝓝 u, V w v < c := (V w).continuous.continuousAt.eventually (gt_mem_nhds hlt')
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hev
  have hlt2 : max (s0 : ℝ) ((u : ℝ) - δ) < u := max_lt (by exact_mod_cast hlt) (by linarith)
  obtain ⟨v, hv1, hv2⟩ := exists_between hlt2
  have hv0 : 0 ≤ v := le_trans s0.2 ((le_max_left _ _).trans hv1.le)
  set x : ℝ≥0 := ⟨v, hv0⟩
  have hxv : ((x : ℝ≥0) : ℝ) = v := rfl
  have hSx : S w ≤ x := by
    rw [← ENNReal.coe_toNNReal hS]; exact_mod_cast (show (s0 : ℝ) ≤ v from (le_max_left _ _).trans hv1.le)
  have hxu : (x : ℝ≥0∞) < hitLeAfter V c S w := by
    rw [← ENNReal.coe_toNNReal h]; exact_mod_cast (show v < (u : ℝ) from hv2)
  have h1 := lt_of_lt_hitLeAfter hSx hxu
  have h2 := hball (show dist x u < δ by
    rw [NNReal.dist_eq, hxv, abs_lt]; constructor <;> linarith [le_max_right (s0 : ℝ) ((u : ℝ) - δ)])
  linarith

/-- The entrance time after a measurable (not necessarily stopping) time is measurable. -/
theorem measurable_hitLeAfter (hV : ∀ u, Measurable fun w => V w u) (c : ℝ) (hS : Measurable S) :
    Measurable (hitLeAfter V c S) := by
  refine measurable_of_Iic fun x => ?_
  induction x using ENNReal.recTopCoe with
  | top => simp
  | coe t =>
    have e : hitLeAfter V c S ⁻¹' Iic (t : ℝ≥0∞) = ⋂ n : ℕ, ⋃ q : ℚ,
        ({w | S w ≤ (min ((q : ℝ).toNNReal) t : ℝ≥0)} ∩ {w | V w (min (q : ℝ).toNNReal t) < c + 1 / ((n : ℝ) + 1)}) := by
      ext w
      simp only [mem_preimage, mem_Iic, mem_iInter, mem_iUnion, mem_inter_iff, mem_ofPred_eq]
      exact hitLeAfter_le_iff t
    rw [e]
    exact MeasurableSet.iInter fun n => MeasurableSet.iUnion fun q =>
      (measurableSet_le hS measurable_const).inter (measurableSet_lt (hV _) measurable_const)

end DMS
end LBMHigherDim
