import ChargeContinuity.A5Wd
import ChargeContinuity.A2Main

/-!
# `StR5`, part 1: one Borel choice of a geodesic, whose set of failure is Borel too

* `exists_good_sel`: ONE Borel map `s` on the records `(M,x,y)` with a BOREL set `B`: for every locally regular `M`, `s r` is a minimizing path if and only if `r ∈ B`, and then it joins `x` to `y`; almost every record (for a given finite law) which has a minimizing path is in `B`.
  Outside `B` the path is constant at a point outside `U`, so it is not minimizing. This makes the clause `geo` of `A_Z` measurable at EVERY shift, also when the law of `h + f_Z` is singular (`StR5` asks nothing of the labels of `Z`).
* `measurableSet_regRel`: the class `𝓡` is a Borel relation between field and point.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology TopologicalSpace PositiveQMetric NonposCharge StrongConfluence StrongConfluence.Tkt
open ChargeContinuity.Skel ChargeContinuity.A5
open scoped ENNReal unitInterval

namespace ChargeContinuity.R5

variable {d : ℕ} {w : Space d → ℝ} {U : Set (Space d)}

/-- the records `(M,x,y)` -/
abbrev Rec (d : ℕ) : Type := LSCMetric (Space d) × (Space d × Space d)

open Classical in
theorem exists_good_sel (hU : IsOpen U) (hw : ContinuousOn w U) (hpos : ∀ x ∈ U, 0 < w x) {x₀ : Space d} (hx₀ : x₀ ∉ U) (μ : Measure (Rec d)) [IsFiniteMeasure μ] :
    ∃ (s : Rec d → C(I, Space d)) (B : Set (Rec d)), Measurable s ∧ MeasurableSet B ∧
      (∀ r : Rec d, Reg r.1.toExtMetric → (IsMin r.1.toExtMetric w U (ext (s r)) 0 1 ↔ r ∈ B)) ∧
      (∀ r ∈ B, ext (s r) 0 = r.2.1 ∧ ext (s r) 1 = r.2.2) ∧
      ∀ᵐ r ∂μ, Reg r.1.toExtMetric → (∃ P u v, IsMin r.1.toExtMetric w U P u v ∧ P u = r.2.1 ∧ P v = r.2.2) → r ∈ B := by
  obtain ⟨s, hs, hsel⟩ := exists_sel hU hw (fun _ : Unit => μ)
  obtain ⟨g, hg, hgw⟩ := exists_borel_wdist hU hw hpos
  have hM : Measurable fun r : Rec d => r.1 := measurable_fst
  let l : Rec d → ℝ := fun r => (cLen (fun p => r.1 p) (s r) 0 1).toReal
  have hl : Measurable l := (measurable_cLen (rdist_metric hM) hs measurable_const measurable_const).ennreal_toReal
  let q : Rec d → Rec d × (C(I, Space d) × ℝ) := fun r => (r, (s r, l r))
  have hq : Measurable q := measurable_id.prodMk (hs.prodMk hl)
  let B : Set (Rec d) := {r | q r ∈ codesIn U ∧ codeCost w U (q r) = g r}
  have hB : MeasurableSet B := ((measurableSet_codesIn hU).preimage hq).inter (measurableSet_eq_fun ((measurable_codeCost hU hw).comp hq) hg)
  refine ⟨fun r => if r ∈ B then s r else ContinuousMap.const I x₀, B, Measurable.ite hB hs measurable_const, hB, fun r hD => ?_, fun r hr => ?_, ?_⟩
  · by_cases hr : r ∈ B
    · simp only [hr, ite_true, iff_true]
      have h1 : codeCost w U (q r) = g r := hr.2
      rw [codeCost_eq hw hD hr.1, hgw r hD] at h1
      refine ⟨hr.1.1.isPath, mapsTo_ext hr.1.2.1, ?_⟩
      have h5 : ext (s r) 0 = r.2.1 := (IccExtend_left _ _).trans hr.1.2.2.1
      have h6 : ext (s r) 1 = r.2.2 := (IccExtend_right _ _).trans hr.1.2.2.2
      rw [h5, h6]; exact h1
    · simp only [hr, ite_false, iff_false]
      exact fun h => hx₀ (h.mapsTo (left_mem_Icc.2 zero_le_one))
  · simp only [hr, ite_true]
    exact ⟨(IccExtend_left _ _).trans hr.1.2.2.1, (IccExtend_right _ _).trans hr.1.2.2.2⟩
  · filter_upwards [hsel ()] with r h hD hP
    obtain ⟨h1, h2, h3, ℓ, h4⟩ := h hD hP
    have e : l r = ℓ := by
      change (cLen (fun p => r.1.toExtMetric p) (s r) 0 1).toReal = ℓ
      rw [cLen_metric, h4.len_total, ENNReal.toReal_ofReal h4.nonneg]
    have hq' : q r ∈ codesIn U := by
      refine ⟨?_, fun t => ?_, ?_, ?_⟩
      · change IsCode (fun p => r.1 p) (s r) (l r)
        rw [e]; exact h4
      · have := h1.mapsTo t.2
        rwa [A5.ext, IccExtend_val] at this
      · exact (IccExtend_left zero_le_one (s r)).symm.trans h2
      · exact (IccExtend_right zero_le_one (s r)).symm.trans h3
    refine ⟨hq', ?_⟩
    rw [codeCost_eq hw hD hq', hgw r hD]
    have h5 := h1.eq
    rw [h2, h3] at h5
    exact h5

section
variable [NeZero d]

theorem measurable_avg (φ : PinDensity (Space d)) (k : ℕ) : Measurable fun q : Distr d × Space d => smoothAvg φ q.1 k q.2 :=
  (measurable_uncurry_of_continuous_of_measurable (u := fun (x : Space d) (g : Distr d) => smoothAvg φ g k x) (fun g => A2.continuous_smoothAvg φ g k)
    fun x => A2.measurable_mean φ (NeZero.pos d) (r := (2 : ℝ)⁻¹ ^ k) (by positivity) x).comp measurable_swap

omit [NeZero d] in
theorem measurable_pin (η : PinDensity (Space d)) : Measurable fun g : Distr d => pinF η g 0 1 :=
  (StrongConfluence.Lfp.measurable_repin η).comp (HigherDimLQGMetric.measurable_affineComp 1 0)

/-- **The class `𝓡` is a Borel relation.** -/
theorem measurableSet_regRel (φ : PinDensity (Space d)) (q δ H k₀ : ℝ) : MeasurableSet {p : Distr d × Space d | p.2 ∈ clsR φ p.1 q δ H k₀} := by
  have hn : Measurable fun p : Distr d × Space d => ‖p.2‖ := measurable_snd.norm
  refine (measurableSet_le measurable_const hn).inter ((measurableSet_le hn measurable_const).inter ?_)
  have e : {p : Distr d × Space d | RegPt φ (pinF (pinA d) p.1 0 1) q δ H k₀ p.2} = ⋂ k : ℕ, {p | k₀ ≤ k → smoothAvg φ (pinF (pinA d) p.1 0 1) k p.2 ≤ (q - δ) * (k * Real.log 2) + H} := by
    ext p; simp [RegPt]
  change MeasurableSet {p : Distr d × Space d | RegPt φ (pinF (pinA d) p.1 0 1) q δ H k₀ p.2}
  rw [e]
  refine MeasurableSet.iInter fun k => ?_
  by_cases hk : k₀ ≤ k
  · simp only [hk, true_imp_iff]
    exact measurableSet_le ((measurable_avg φ k).comp (((measurable_pin (pinA d)).comp measurable_fst).prodMk measurable_snd)) measurable_const
  · simp only [hk, false_imp_iff, ofPred_true, MeasurableSet.univ]

end

end ChargeContinuity.R5
