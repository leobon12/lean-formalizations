import AlmostSureLFPP.NogDet
import AlmostSureLFPP.SkelD2
import AlmostSureLFPP.NzrMetric

/-!
# Step B9: no gain, from medians (tools)

The proof of B9 is `SkelCh.b9_of` in `SkelChFit.lean`:

`X = D(C_s, ∂C_{2s})` has the only median `1` (D2), `X_n` is the same cost for `T_n` and has the lower median `1`; `k < 1`.
* `D → T_n`: take `m > 1` with `k m < 1`. Then `P(X < m) > 1/2`, so by D1 `P(D(C_{s-ρ}, ∂C_{2s+ρ}) ≤ m) > 1/2` for some `ρ > 0`, and on this event, if the partners exist, `X_n ≤ k m`. So `P(X_n ≤ k m) ≥ 1/2` for a large `n`, against `Med X_n = 1`.
* `T_n → D`: `P(X_n ≤ m) ≥ 1/2`, so `P(D(C_{s+ρ}, ∂C_{2s-ρ}) ≤ k m) ≥ 1/2` for every `ρ > 0`; but `P(X > k m) > 1/2` and the inner costs increase to `X`. Neither D1 nor D2 is used here.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology PositiveQMetric NonposCharge
open HigherDimLFPP.DGZ (cbox obox)
open HigherDimLQGMetric.DGZ (lsph)
open HigherDimLQGMetric (normLGFLaw IsNormalizedLGF)
open scoped ENNReal

namespace AlmostSureLFPP.Nog
open Skel
variable {d : ℕ}

/-! ### Probability -/

section
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- If almost every point of `S` is in `A_j` for all large `j`, then `P(A_j) > c` for some `j`, for every `c < P(S)`. No measurability. -/
theorem exists_gt {S : Set Ω} {A : ℕ → Set Ω} {c : ℝ≥0∞} (hc : c < P S) (h : ∀ᵐ ω ∂P, ω ∈ S → ∀ᶠ j in atTop, ω ∈ A j) : ∃ j, c < P (A j) := by
  have hm : Monotone fun j => ⋂ i ≥ j, A i := fun j j' hj => iInter₂_mono' fun i hi => ⟨i, hj.trans hi, Subset.rfl⟩
  have h1 : P S ≤ P (⋃ j, ⋂ i ≥ j, A i) := measure_mono_ae <| by
    filter_upwards [h] with ω hω hS
    obtain ⟨j, hj⟩ := eventually_atTop.1 (hω hS)
    exact mem_iUnion.2 ⟨j, mem_iInter₂.2 hj⟩
  rw [hm.measure_iUnion] at h1
  obtain ⟨j, hj⟩ := lt_iSup_iff.1 (hc.trans_le h1)
  exact ⟨j, hj.trans_le (measure_mono (iInter₂_subset j le_rfl))⟩

/-- `P(A) ≤ c` if `A` is contained in `B_n ∪ bad_n` for large `n`, `P(B_n) ≤ c`, `P(bad_n) → 0`. -/
theorem le_of_bad {A : Set Ω} {B bad : ℕ → Set Ω} {c : ℝ≥0∞} (hb : Tendsto (fun n => P (bad n)) atTop (𝓝 0)) (h : ∀ᶠ n in atTop, P A ≤ P (B n ∪ bad n)) (hB : ∀ n, P (B n) ≤ c) : P A ≤ c := by
  have h1 : Tendsto (fun n => c + P (bad n)) atTop (𝓝 c) := by simpa using tendsto_const_nhds.add hb
  refine ge_of_tendsto h1 ?_
  filter_upwards [h] with n hn
  exact hn.trans ((measure_union_le _ _).trans (add_le_add_left (hB n) _))

theorem lt_half_of_lt_med {X : Ω → ℝ≥0∞} {m : ℝ≥0∞} (h : m < lowerMed P X) : P {ω | X ω ≤ m} < 2⁻¹ := not_le.1 fun h1 => absurd (sInf_le h1 : lowerMed P X ≤ m) (not_le.2 h)

theorem half_le_of_med_lt {X : Ω → ℝ≥0∞} {m : ℝ≥0∞} (h : lowerMed P X < m) : 2⁻¹ ≤ P {ω | X ω ≤ m} := by
  obtain ⟨m', hm', hlt⟩ := sInf_lt_iff.1 h
  exact le_trans hm' (measure_mono fun ω hω => le_trans hω hlt.le)

theorem half_le_of_lt [IsProbabilityMeasure P] {X : Ω → ℝ≥0∞} (hX : Measurable X) {m : ℝ≥0∞} (h : P {ω | X ω < m} ≤ 2⁻¹) : 2⁻¹ ≤ P {ω | m ≤ X ω} := by
  have he : {ω | m ≤ X ω} = {ω | X ω < m}ᶜ := by ext ω; simp
  have hm : MeasurableSet {ω | X ω < m} := hX measurableSet_Iio
  rw [he, prob_compl_eq_one_sub hm, ← ENNReal.one_sub_inv_two]
  exact tsub_le_tsub_left h 1

theorem half_lt_of_lt [IsProbabilityMeasure P] {X : Ω → ℝ≥0∞} (hX : Measurable X) {m : ℝ≥0∞} (h : P {ω | X ω ≤ m} < 2⁻¹) : 2⁻¹ < P {ω | m < X ω} := by
  have he : {ω | m < X ω} = {ω | X ω ≤ m}ᶜ := by ext ω; simp
  have hm : MeasurableSet {ω | X ω ≤ m} := hX measurableSet_Iic
  rw [he, prob_compl_eq_one_sub hm]
  by_contra hcon
  have h1 := (tsub_le_iff_right.1 (not_lt.1 hcon)).trans_lt (ENNReal.add_lt_add_left (by simp) h)
  rw [ENNReal.inv_two_add_inv_two] at h1
  exact lt_irrefl _ h1

end

/-- a sequence `ρ_j ↓ 0` in `(0, r)` -/
theorem exists_radii {r : ℝ} (hr : 0 < r) : ∃ ρ : ℕ → ℝ, (∀ j, 0 < ρ j ∧ ρ j < r) ∧ Tendsto ρ atTop (𝓝[>] 0) := by
  obtain ⟨u, -, h1, h2⟩ := exists_seq_strictAnti_tendsto' hr
  exact ⟨u, h1, tendsto_nhdsWithin_iff.2 ⟨h2, Eventually.of_forall fun j => (h1 j).1⟩⟩

/-- `m > 1`, `m ≤ 2` with `k m < 1` -/
theorem exists_factor {k : ℝ} (hk : k < 1) : ∃ m : ℝ, 1 < m ∧ m ≤ 2 ∧ ENNReal.ofReal k * ENNReal.ofReal m < 1 := by
  have h1 : Tendsto (fun m : ℝ => k * m) (𝓝[>] 1) (𝓝 (k * 1)) := ((continuous_const.mul continuous_id).tendsto 1).mono_left nhdsWithin_le_nhds
  rw [mul_one] at h1
  obtain ⟨m, hm, h2⟩ := ((h1.eventually (gt_mem_nhds hk)).and (Ioo_mem_nhdsGT one_lt_two)).exists
  exact ⟨m, h2.1, h2.2.le, by rw [← ENNReal.ofReal_mul' (by linarith [h2.1])]; exact ENNReal.ofReal_lt_one.2 hm⟩

/-! ### The metric -/

section Metric
variable {ψ q : ℝ} {D : Distribution d → LSCMetric (Space d)} {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {h : Ω → Distribution d}

omit [IsProbabilityMeasure P] in
theorem measurable_cross (hD : IsLQGMetric ψ q D) (hh : IsNormalizedLGF h P) (a b : ℝ) : Measurable fun ω => crossT (D (h ω)) a b :=
  (Nzr.measurable_setDist hD (isCompact_cbox (0 : Space d) a) (isCompact_lsph (0 : Space d) b)).comp hh.1.measurable

/-- the lower median of the crossing cost of a normalized metric is `1` -/
theorem med_cross (hd : 2 ≤ d) (hD : IsLQGMetric ψ q D) (hh : IsNormalizedLGF h P) {s : ℝ} (hN : IsNormalized s D) : lowerMed P (fun ω => crossT (D (h ω)) s (2 * s)) = 1 :=
  (ST.lowerMed_normLGFLaw hd hh (Nzr.measurable_setDist hD (isCompact_cbox (0 : Space d) s) (isCompact_lsph (0 : Space d) (2 * s)))).symm.trans hN

/-- D2 for the crossing cost -/
theorem uniqMed_cross (h2 : StD2 d) (hd : 2 ≤ d) (hc : IsCh d ψ q) (hD : IsLQGMetric ψ q D) (hh : IsNormalizedLGF h P) {s : ℝ} (hs : 0 < s) (hs' : s < 1 / (100 * √d)) :
    UniqMed P fun ω => crossT (D (h ω)) s (2 * s) := by
  obtain ⟨h1, h3, -⟩ := HigherDimLQGMetric.normLGFLaw_spec d hd
  have he : (fun g => shell s (AllChargeCovariance.intDist (D g).toExtMetric)) =ᵐ[normLGFLaw d] fun g => crossT (D g) s (2 * s) :=
    (ST.ae_isLength hD (normLGFLaw d) id h3).mono fun ω hω => congrArg (fun F => crossT F s (2 * s)) (funext fun p => ST.intDist_univ hω p.1 p.2)
  have hm : Measurable fun g => crossT (D g) s (2 * s) := Nzr.measurable_setDist hD (isCompact_cbox (0 : Space d) s) (isCompact_lsph (0 : Space d) (2 * s))
  have hu := h2 hd ψ q D (shell s) hc hD (.shell hs hs') (hm.aemeasurable.congr he.symm)
  refine uniqMed_comp hd hh hm.aemeasurable fun m hm' => ?_
  rw [← lowerMed_congr he]
  refine hu m ⟨hm'.1.trans_eq (measure_congr ?_), hm'.2.trans_eq (measure_congr ?_)⟩ <;>
  · filter_upwards [he] with ω hω
    exact propext (by rw [hω])

end Metric

end AlmostSureLFPP.Nog
