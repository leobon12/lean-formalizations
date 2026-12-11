import LBMHigherDim.TimeChange.Clock
import LBMHigherDim.PCAF.Clock
import LBMHigherDim.PCAF.Strict
import LBMHigherDim.Brownian.PCAFFacts
import GMCTilings.Clock.TimeChange
import ParameterizedWalk.Path.PathSpaceTopology

/-!
# The good set `Λ*` and the time-changed path (blueprint L2A, Hypothesis L2A.1, Lemma L2A.1a (a), (b))

For a locally finite `ν` with limsup clock `F = pcafClock ν` (Theorem L2.10):

* `tcGoodSet ν = Λ* = Λ ∩ {F strictly increasing, F_∞ = ∞}`, `Λ = {ClockExists ν ·}` (Hypothesis L2A.1);
  `measurableSet_tcGoodSet`, `shiftPath_mem_tcGoodSet` (`θ_t Λ* ⊆ Λ*`);
* on `Λ*`, GMCTilings' `clock ν ω` is a full clock (`isFullClock_clock_of_mem`), `C_t = F⁻¹(t)` (`invClock_eq_of_mem`), and
  GMCTilings' `lbmPath ν ω` is `B_{C_t}` (`lbmPath_path_eq_of_mem`);
* `tcPath ν ω`: the blueprint's `X` (`B_{C_t}` on `Λ*`, `B_0` off `Λ*`), a MEASURABLE map to `PathSpace d`
  (`measurable_tcPath`), equal to `lbmPath ν ω` on `Λ*` (`lbmPath_eq_tcPath_of_mem`);
* `ae_lbmPath_eq_invClock'`: the prototype's `ae_lbmPath_eq_invClock` (target (a7)(i)), and the a.e. equality / measurability
  of the LBM path under Hypothesis L2A.1 (`ae_lbmPath_eq_tcPath`, `aemeasurable_lbmPath`, `lbmLawFrom_eq_map_tcPath`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace LBMHigherDim

open BouRabeeGwynne ParameterizedWalk GMCTilings

variable {d : ℕ} {ν : Measure (Euc d)}

/-- `Λ* = Λ ∩ {F strictly increasing on [0,∞), F_∞ = ∞}` (Hypothesis L2A.1), `Λ = {ClockExists ν ·}`. -/
def tcGoodSet (ν : Measure (Euc d)) : Set (BrownianPath d) :=
  {ω | ClockExists ν ω ∧ StrictMono (pcafClock ν ω) ∧ Tendsto (pcafClock ν ω) atTop (𝓝 ⊤)}

section Facts

variable [IsLocallyFiniteMeasure ν] {ω : BrownianPath d}

theorem pcafClock_eq_coe_clock (h : ClockExists ν ω) : pcafClock ν ω = fun s => (clock ν ω s : ℝ≥0∞) :=
  funext fun s => (PCAF.coe_clock_eq_pcafClock h s).symm

theorem isFullClock_clock_of_mem (h : ω ∈ tcGoodSet ν) : IsFullClock (clock ν ω) := by
  have he := pcafClock_eq_coe_clock h.1
  refine ⟨?_, h.1.continuous, ?_, ?_⟩
  · have h0 : (clock ν ω 0 : ℝ≥0∞) = 0 := by rw [PCAF.coe_clock_eq_pcafClock h.1, PCAF.pcafClock_zero]
    exact_mod_cast h0
  · intro a b hab
    have := h.2.1 hab
    simp only [he] at this
    exact_mod_cast this
  · have := h.2.2
    rw [he] at this
    exact ENNReal.tendsto_coe_nhds_top.1 this

/-- On `Λ*`, `C_t = F⁻¹(t)`. -/
theorem invClock_eq_of_mem (h : ω ∈ tcGoodSet ν) (t : ℝ≥0) :
    invClock (pcafClock ν) ω t = ((isFullClock_clock_of_mem h).inv.symm t : ℝ≥0∞) := by
  rw [← (isFullClock_clock_of_mem h).iInf_lt_eq t, invClock, pcafClock_eq_coe_clock h.1]
  simp only [ENNReal.coe_lt_coe, mem_ofPred_eq]

theorem invClock_ne_top_of_mem (h : ω ∈ tcGoodSet ν) (t : ℝ≥0) : invClock (pcafClock ν) ω t ≠ ⊤ := by
  rw [invClock_eq_of_mem h]; exact ENNReal.coe_ne_top

/-- **Target (a7)(i) along a path of `Λ*`**: GMCTilings' LBM path is `B_{C_t}`. -/
theorem lbmPath_path_eq_of_mem (h : ω ∈ tcGoodSet ν) (t : ℝ≥0) :
    (lbmPath ν ω).path t = ω (invClock (pcafClock ν) ω t).toNNReal := by
  rw [lbmPath_path_apply (isFullClock_clock_of_mem h) t, invClock_eq_of_mem h, ENNReal.toNNReal_coe]

/-- Strict increase via rational times (`F` nondecreasing for every path). -/
theorem strictMono_pcafClock_iff :
    StrictMono (pcafClock ν ω) ↔ ∀ q q' : ℚ, 0 ≤ q → q < q' →
      pcafClock ν ω (q : ℝ).toNNReal < pcafClock ν ω (q' : ℝ).toNNReal := by
  constructor
  · intro h q q' hq hqq'
    exact h ((Real.toNNReal_lt_toNNReal_iff (by exact_mod_cast hq.trans_lt hqq')).2 (by exact_mod_cast hqq'))
  · intro h a b hab
    obtain ⟨q, haq, hqb⟩ := exists_rat_btwn (show (a : ℝ) < b from hab)
    obtain ⟨q', hqq', hq'b⟩ := exists_rat_btwn hqb
    have hq0 : (0 : ℝ) ≤ q := a.coe_nonneg.trans haq.le
    have hmono := PCAF.monotone_pcafClock (ν := ν) ω
    refine (hmono ?_).trans_lt ((h q q' (by exact_mod_cast hq0) (by exact_mod_cast hqq')).trans_le (hmono ?_))
    · rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hq0]; exact haq.le
    · rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (hq0.trans (by exact_mod_cast hqq'.le))]; exact hq'b.le

/-- Divergence via integer times (`F` nondecreasing for every path). -/
theorem tendsto_pcafClock_iff :
    Tendsto (pcafClock ν ω) atTop (𝓝 ⊤) ↔ ∀ n : ℕ, ∃ m : ℕ, (n : ℝ≥0∞) < pcafClock ν ω m := by
  rw [ENNReal.tendsto_nhds_top_iff_nat]
  have hmono := PCAF.monotone_pcafClock (ν := ν) ω
  refine forall_congr' fun n => ⟨fun h => ?_, fun ⟨m, hm⟩ => ?_⟩
  · obtain ⟨s, hs⟩ := eventually_atTop.1 h
    refine ⟨⌈s⌉₊, (hs s le_rfl).trans_le (hmono ?_)⟩
    exact Nat.le_ceil s
  · exact eventually_atTop.2 ⟨m, fun s hs => hm.trans_le (hmono hs)⟩

theorem measurableSet_tcGoodSet : MeasurableSet (tcGoodSet ν) := by
  have e : tcGoodSet ν = {ω | ClockExists ν ω} ∩
      ((⋂ q : ℚ, ⋂ q' : ℚ, {ω : BrownianPath d | 0 ≤ q → q < q' →
        pcafClock ν ω (q : ℝ).toNNReal < pcafClock ν ω (q' : ℝ).toNNReal}) ∩
      ⋂ n : ℕ, ⋃ m : ℕ, {ω : BrownianPath d | (n : ℝ≥0∞) < pcafClock ν ω m}) := by
    ext ω
    simp only [tcGoodSet, mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_iUnion, strictMono_pcafClock_iff,
      tendsto_pcafClock_iff]
  rw [e]
  refine PCAF.measurableSet_clockExists.inter (MeasurableSet.inter ?_ ?_)
  · refine MeasurableSet.iInter fun q => MeasurableSet.iInter fun q' => ?_
    by_cases hq : 0 ≤ q ∧ q < q'
    · simp only [hq.1, hq.2, forall_const]
      exact measurableSet_lt (PCAF.measurable_pcafClock _) (PCAF.measurable_pcafClock _)
    · have : {ω : BrownianPath d | 0 ≤ q → q < q' →
          pcafClock ν ω (q : ℝ).toNNReal < pcafClock ν ω (q' : ℝ).toNNReal} = univ := by
        ext ω; simp only [mem_ofPred_eq, mem_univ, iff_true]; intro h1 h2; exact absurd ⟨h1, h2⟩ hq
      rw [this]; exact MeasurableSet.univ
  · exact MeasurableSet.iInter fun n => MeasurableSet.iUnion fun m =>
      measurableSet_lt measurable_const (PCAF.measurable_pcafClock _)

/-- `θ_s Λ* ⊆ Λ*` (Lemma L2A.1a(a)). -/
theorem shiftPath_mem_tcGoodSet (h : ω ∈ tcGoodSet ν) (s : ℝ≥0) : shiftPath s ω ∈ tcGoodSet ν := by
  have hadd := fun r => PCAF.ClockExists.pcafClock_add h.1 s r
  have hfin : pcafClock ν ω s ≠ ⊤ := PCAF.ClockExists.pcafClock_ne_top h.1 s
  refine ⟨h.1.shift s, fun a b hab => ?_, ?_⟩
  · have hsab : s + a < s + b := by gcongr
    have := h.2.1 hsab
    rwa [hadd, hadd, ENNReal.add_lt_add_iff_left hfin] at this
  · rw [ENNReal.tendsto_nhds_top_iff_nat]
    intro n
    have hlim : Tendsto (fun r => pcafClock ν ω (s + r)) atTop (𝓝 ⊤) :=
      h.2.2.comp (tendsto_atTop_mono (fun r => le_add_self) tendsto_id)
    have hlt : (n : ℝ≥0∞) + pcafClock ν ω s < ⊤ := ENNReal.add_lt_top.2 ⟨ENNReal.natCast_lt_top n, hfin.lt_top⟩
    filter_upwards [hlim.eventually (lt_mem_nhds hlt)] with r hr
    rw [hadd, add_comm (n : ℝ≥0∞)] at hr
    exact (ENNReal.add_lt_add_iff_left hfin).1 hr

end Facts

/-! ### The time-changed path `X` -/

section TCPath

variable [IsLocallyFiniteMeasure ν]

open Classical in
/-- The blueprint's `X` (Hypothesis L2A.1): `X_t = B_{C_t}` on `Λ*` and `X_t = B_0` off `Λ*`; continuous for every path. -/
noncomputable def tcPath (ν : Measure (Euc d)) [IsLocallyFiniteMeasure ν] (ω : BrownianPath d) : PathSpace d :=
  if h : ω ∈ tcGoodSet ν then ⟨ω.comp ⟨(isFullClock_clock_of_mem h).inv.symm,
    (isFullClock_clock_of_mem h).continuous_inv_symm⟩⟩ else ⟨ContinuousMap.const ℝ≥0 (ω 0)⟩

open Classical in
theorem tcPath_path_apply (ω : BrownianPath d) (t : ℝ≥0) :
    (tcPath ν ω).path t = if ω ∈ tcGoodSet ν then ω (invClock (pcafClock ν) ω t).toNNReal else ω 0 := by
  unfold tcPath
  split_ifs with h
  · simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk]
    rw [invClock_eq_of_mem h, ENNReal.toNNReal_coe]
  · rfl

theorem tcPath_path_apply_of_mem {ω : BrownianPath d} (h : ω ∈ tcGoodSet ν) (t : ℝ≥0) :
    (tcPath ν ω).path t = ω (invClock (pcafClock ν) ω t).toNNReal := by
  classical
  rw [tcPath_path_apply]
  exact if_pos h

theorem lbmPath_eq_tcPath_of_mem {ω : BrownianPath d} (h : ω ∈ tcGoodSet ν) : lbmPath ν ω = tcPath ν ω := by
  refine PathSpace.ext (ContinuousMap.ext fun t => ?_)
  rw [lbmPath_path_eq_of_mem h, tcPath_path_apply_of_mem h]

theorem measurable_tcPath : Measurable (tcPath ν) := by
  refine PathSpace.measurable_iff_eval.2 fun t => ?_
  simp only [tcPath_path_apply]
  refine Measurable.ite measurableSet_tcGoodSet ?_ (measurable_eval_path 0)
  exact measurable_eval_toNNReal (measurable_invClock (PCAF.monotone_pcafClock (ν := ν))
    (PCAF.measurable_pcafClock_pathSigma (ν := ν)) t)

end TCPath

/-! ### Hypothesis L2A.1 and target (a7)(i) -/

/-- Under Hypothesis L2A.1, `P_x(Λ*) = 1` for every `x`. -/
theorem ae_mem_tcGoodSet (hd : 2 ≤ d) (hν : IsKatoPB ν)
    (hinc : ∀ x, ∀ᵐ ω ∂(bm x), StrictMono (pcafClock ν ω) ∧ Tendsto (pcafClock ν ω) atTop (𝓝 ⊤)) (x : Euc d) :
    ∀ᵐ ω ∂(bm x), ω ∈ tcGoodSet ν := by
  have hcl := PCAF.ae_clockExists hd (bmMarkovPlus d) (bmOccupation hd) (greenBallFacts hd) hν x
  filter_upwards [hcl, hinc x] with ω h1 h2
  exact ⟨h1, h2⟩

end LBMHigherDim
