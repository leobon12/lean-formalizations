import NonposCharge.Proofs.S15LevMeas
import NonposCharge.Proofs.S15ScaLev
import NonposCharge.Proofs.S15Sep
import NonposCharge.Proofs.S15EpiCross

/-!
# Lemma 15.15 (`lem:lev2`): a fixed level is almost surely good

Step 2: the probability that `r > 0` is bad for `(D_{h^p}, N, z)` does not depend on `r`, by scaling. Step 3: almost surely only countably many levels are bad, so by Fubini almost every level in `[1,2]` has probability zero.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set
open PositiveQMetric HigherDimLQGMetric
open scoped NNReal ENNReal

namespace NonposCharge.Proofs

variable {d : ℕ}

local instance : MeasurableSpace (LSC d) := borel _
local instance : BorelSpace (LSC d) := ⟨rfl⟩

/-- Fubini for a null measurable set, one direction. -/
theorem ae_section_null {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν]
    {s : Set (α × β)} (hs : NullMeasurableSet s (μ.prod ν)) (h : ∀ᵐ x ∂μ, ν {y | (x, y) ∈ s} = 0) : ∀ᵐ y ∂ν, μ {x | (x, y) ∈ s} = 0 := by
  obtain ⟨t, hts, ht, he⟩ := hs.exists_measurable_subset_ae_eq
  have h1 : μ.prod ν s = 0 := by
    rw [← measure_congr he]
    refine Measure.measure_prod_null_of_ae_null ht ?_
    filter_upwards [h] with x hx
    exact measure_mono_null (fun y hy => hts hy) hx
  have h2 : ν.prod μ (Prod.swap ⁻¹' s) = 0 := Measure.measurePreserving_swap.quasiMeasurePreserving.preimage_null h1
  exact Measure.measure_ae_null_of_prod_null h2

/-- Badness is not changed by a similarity of the space and a positive factor of the metric. `T = (<)`: inner, `T = (>)`: outer. -/
theorem bad_similarity {φ ψ : LSC d} {N : Seminorm ℝ (Space d)} {z : Space d} {r : ℝ} (hr : 0 < r) {a : ℝ≥0∞} (ha : a ≠ 0) (ha' : a ≠ ∞)
    (h : ∀ u v, φ (r • u + z, r • v + z) = a * ψ (u, v)) (T : ℝ → ℝ → Prop) (hT : ∀ s, T (r * s) r ↔ T s 1) :
    (∃ x, (∃ y, y ≠ x ∧ φ (x, y) < ∞) ∧ N (x - z) = r ∧ ∃ e : ℝ≥0∞, 0 < e ∧ ∀ y, T (N (y - z)) r → e ≤ φ (y, x)) ↔
      ∃ x, (∃ y, y ≠ x ∧ ψ (x, y) < ∞) ∧ N (x - 0) = 1 ∧ ∃ e : ℝ≥0∞, 0 < e ∧ ∀ y, T (N (y - 0)) 1 → e ≤ ψ (y, x) := by
  have hsur : Function.Surjective fun u : Space d => r • u + z := fun x => ⟨r⁻¹ • (x - z), by simp [smul_smul, hr.ne']⟩
  have hN : ∀ u : Space d, N (r • u + z - z) = r * N (u - 0) := fun u => by
    rw [add_sub_cancel_right, sub_zero, map_smul_eq_mul, Real.norm_of_nonneg hr.le]
  rw [hsur.exists]
  refine exists_congr fun u => and_congr ?_ (and_congr ?_ ?_)
  · rw [hsur.exists]
    refine exists_congr fun v => and_congr ?_ ?_
    · simp [hr.ne']
    · simp only [h, ENNReal.mul_lt_top_iff]
      constructor
      · rintro (h1 | h1 | h1)
        exacts [h1.2, absurd h1 ha, h1 ▸ ENNReal.zero_lt_top]
      · exact fun h1 => Or.inl ⟨ha'.lt_top, h1⟩
  · simp only [hN]
    exact ⟨fun h1 => mul_left_cancel₀ hr.ne' (h1.trans (mul_one r).symm), fun h1 => by rw [h1, mul_one]⟩
  · constructor
    · rintro ⟨e, he, h1⟩
      refine ⟨e / a, ENNReal.div_pos he.ne' ha', fun v hv => ENNReal.div_le_of_le_mul' ?_⟩
      rw [← h]
      exact h1 _ (by rw [hN]; exact (hT _).2 hv)
    · rintro ⟨e, he, h1⟩
      refine ⟨a * e, ENNReal.mul_pos ha he.ne', hsur.forall.2 fun v hv => ?_⟩
      rw [h]
      gcongr
      exact h1 v ((hT _).1 (by rwa [← hN]))

/-- inner bad or outer bad -/
def LBad (φ : LSC d) (N : Seminorm ℝ (Space d)) (z : Space d) (r : ℝ) : Prop := IBad φ N z r ∨ OBad φ N z r

theorem lBad_similarity {φ ψ : LSC d} {N : Seminorm ℝ (Space d)} {z : Space d} {r : ℝ} (hr : 0 < r) {a : ℝ≥0∞} (ha : a ≠ 0) (ha' : a ≠ ∞)
    (h : ∀ u v, φ (r • u + z, r • v + z) = a * ψ (u, v)) : LBad φ N z r ↔ LBad ψ N 0 1 :=
  or_congr (bad_similarity hr ha ha' h (· < ·) fun s => by simpa using mul_lt_mul_iff_right₀ (a := r) (b := s) (c := 1) hr)
    (bad_similarity hr ha ha' h (fun s t => t < s) fun s => by simpa using mul_lt_mul_iff_right₀ (a := r) (b := 1) (c := s) hr)

theorem nullMeasurable_lBad_one (N : Seminorm ℝ (Space d)) (ν : Measure (LSC d)) [IsFiniteMeasure ν] :
    NullMeasurableSet {φ : LSC d | LBad φ N 0 1} ν := by
  have hm : Measurable fun φ : LSC d => (φ, (1 : ℝ)) := measurable_id.prodMk measurable_const
  exact (nullMeasurable_bad N 0 (ν.map fun φ => (φ, (1 : ℝ)))).preimage ⟨hm, Measure.AbsolutelyContinuous.rfl⟩

variable [NeZero d] {K : NoiseKernel d}

/-- Step 2: the probability that `r` is bad does not depend on `r`. -/
theorem measure_lBad_eq (hd : 3 ≤ d) {ξ q : ℝ} {D : Distribution d → LSCMetric (Space d)} (hD : IsStrongExpMetric ξ q D)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (pin : Pinning d) (N : Seminorm ℝ (Space d)) (z : Space d) {r : ℝ} (hr : 0 < r) :
    P {ω | LBad (D (S.hp pin ω)).toEpigraph N z r} = (wholeSpaceLaw ⟨d, hd⟩).map (fun η => (D η).toEpigraph) {φ | LBad φ N 0 1} := by
  have := S.isProbabilityMeasure
  have hY : Measurable fun η => (D η).toEpigraph := LSCMetric.measurable_toEpigraph.comp hD.measurable
  have hw := (S.isWholeSpaceLGF_hp pin).affineComp hr z
  have hn := hw.isNormalizedLGF_normalize (by omega) (hw.ae_exists_tendsto_sphereAvgSeq (by omega) zero_lt_one 0)
  set c : Ω → ℝ := fun ω => sphereAvg (affineComp r z (S.hp pin ω)) 1 0 with hc
  set h' : Ω → Distribution d := fun ω => addConst (affineComp r z (S.hp pin ω)) (-c ω) with hh'
  have hin : IsLGFPlusCont h' P := ⟨hn.1.measurable, fun _ => 0, measurable_const, by simpa only [ofCont_zero, sub_zero] using hn.1⟩
  have h1 : ∀ᵐ ω ∂P, ∀ u v : Space d, D (S.hp pin ω) (r • u + z, r • v + z) = D (addConst (affineComp r z (S.hp pin ω)) (q * Real.log r)) (u, v) :=
    IsLGFPlusCont.of_type hd K (fun η => ∀ u v : Space d, D η (r • u + z, r • v + z) = D (addConst (affineComp r z η) (q * Real.log r)) (u, v))
      (fun P _ η hη => hD.covariance P η hη r hr z) P _ (S.isLGFPlusCont_hp pin)
  have h2 : ∀ᵐ ω ∂P, ∀ (c : ℝ) (x y : Space d), D (addConst (h' ω) c) (x, y) = ENNReal.ofReal (Real.exp (ξ * c)) * D (h' ω) (x, y) :=
    IsLGFPlusCont.of_type hd K (fun η => ∀ (c : ℝ) (x y : Space d), D (addConst η c) (x, y) = ENNReal.ofReal (Real.exp (ξ * c)) * D η (x, y))
      (fun P _ η hη => hD.addConst P η hη) P _ hin
  have h3 : P {ω | LBad (D (S.hp pin ω)).toEpigraph N z r} = P {ω | LBad (D (h' ω)).toEpigraph N 0 1} := by
    refine measure_congr ?_
    filter_upwards [h1, h2] with ω h1 h2
    refine propext (lBad_similarity hr (a := ENNReal.ofReal (Real.exp (ξ * (c ω + q * Real.log r)))) (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
      ENNReal.ofReal_ne_top fun u v => ?_)
    have h4 : addConst (affineComp r z (S.hp pin ω)) (q * Real.log r) = addConst (h' ω) (c ω + q * Real.log r) := by
      rw [hh', addConst_addConst, neg_add_cancel_left]
    have h5 := h1 u v
    rw [h4, h2] at h5
    exact h5
  have hm : Measurable fun ω => (D (h' ω)).toEpigraph := hY.comp hn.1.measurable
  have h6 : (wholeSpaceLaw ⟨d, hd⟩).map (fun η => (D η).toEpigraph) = P.map fun ω => (D (h' ω)).toEpigraph := by
    rw [← wholeSpaceLaw_bridge ⟨d, hd⟩ P hn, Measure.map_map hY hn.1.measurable]; rfl
  rw [h3, h6, Measure.map_apply₀ hm.aemeasurable (nullMeasurable_lBad_one N _)]
  rfl

/-- Step 3, first part: almost surely only countably many levels are bad. -/
theorem ae_countable_lBad (hd : 3 ≤ d) {ξ : ℝ} {D : Distribution d → LSCMetric (Space d)} (hD : IsContactLimit K ξ D)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (pin : Pinning d) (N : Seminorm ℝ (Space d)) (hN : ∀ x, N x = 0 → x = 0) (z : Space d) :
    ∀ᵐ ω ∂P, {r : ℝ | LBad (D (S.hp pin ω)).toEpigraph N z r}.Countable := by
  have := S.isProbabilityMeasure
  have hreg : ∀ᵐ ω ∂P, IsLocallyRegular (D (S.hp pin ω)).toExtMetric ∧ HasContactProperty (D (S.hp pin ω)).toExtMetric :=
    IsLGFPlusCont.of_type hd K (fun η => IsLocallyRegular (D η).toExtMetric ∧ HasContactProperty (D η).toExtMetric)
      (fun P _ η hη => hD.2 P η hη) P (S.hp pin) (S.isLGFPlusCont_hp pin)
  -- countably many balls
  let B : ℕ × ℕ → Set (Space d) := fun k => Metric.closedBall (TopologicalSpace.denseSeq (Space d) k.1) (1 / ((k.2 : ℝ) + 1))
  have hB : ∀ (z : Space d) (r : ℝ), 0 < r → ∃ k, B k ⊆ Metric.closedBall z r := fun z r hr => by
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (half_pos hr)
    obtain ⟨m, hm⟩ := (TopologicalSpace.denseRange_denseSeq (Space d)).exists_dist_lt z (half_pos hr)
    exact ⟨(m, n), Metric.closedBall_subset_closedBall' (by rw [dist_comm]; linarith)⟩
  have hfin : ∀ᵐ ω ∂P, ∀ k l, Disjoint (B k) (B l) → ∃ x ∈ B k, ∃ y ∈ B l, D (S.hp pin ω) (x, y) < ∞ := by
    refine ae_all_iff.2 fun k => ae_all_iff.2 fun l => ?_
    by_cases h : Disjoint (B k) (B l)
    · filter_upwards [ae_exists_finite hd hD.1.1 S pin (by positivity) (by positivity) h] with ω hω _ using hω
    · exact Eventually.of_forall fun _ h' => absurd h' h
  filter_upwards [hreg, hfin] with ω h1 h2
  have h3 := countable_bad_levels (exists_countable_dense_nonsing hd h1.1 h1.2 fun z₁ z₂ r₁ r₂ hr₁ hr₂ hdis => by
    obtain ⟨k, hk⟩ := hB z₁ r₁ hr₁
    obtain ⟨l, hl⟩ := hB z₂ r₂ hr₂
    obtain ⟨x, hx, y, hy, hxy⟩ := h2 k l (hdis.mono hk hl)
    exact (iInf₂_le_of_le x (hk hx) (iInf₂_le y (hl hy))).trans_lt hxy) N hN z
  simpa only [innerBad_iff, outerBad_iff, LBad] using h3

set_option linter.unusedVariables false in
/-- **Lemma 15.15** (`lem:lev2`), a fixed level is almost surely good. -/
theorem fixed_level_good (hd : 3 ≤ d) {ξ : ℝ} (hξ : 0 < ξ) {D : Distribution d → LSCMetric (Space d)} (hD : IsContactLimit K ξ D)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (pin : Pinning d) (N : Seminorm ℝ (Space d)) (hN : ∀ x, N x = 0 → x = 0) (z : Space d) {r : ℝ} (hr : 0 < r) :
    ∀ᵐ ω ∂P, ¬ InnerBad (D (S.hp pin ω)).toExtMetric N z r ∧ ¬ OuterBad (D (S.hp pin ω)).toExtMetric N z r := by
  have := S.isProbabilityMeasure
  let ρ : Measure ℝ := volume.restrict (Icc 1 2)
  have hρ : NeZero ρ := ⟨by simp [ρ, Measure.restrict_eq_zero]⟩
  have hY : Measurable fun ω => (D (S.hp pin ω)).toEpigraph :=
    (LSCMetric.measurable_toEpigraph.comp hD.1.1.measurable).comp (S.measurable_hp pin)
  have hF : Measurable fun p : Ω × ℝ => ((D (S.hp pin p.1)).toEpigraph, p.2) := (hY.comp measurable_fst).prodMk measurable_snd
  have hs : NullMeasurableSet {p : Ω × ℝ | LBad (D (S.hp pin p.1)).toEpigraph N z p.2} (P.prod ρ) :=
    (nullMeasurable_bad N z ((P.prod ρ).map fun p => ((D (S.hp pin p.1)).toEpigraph, p.2))).preimage ⟨hF, Measure.AbsolutelyContinuous.rfl⟩
  have h1 := ae_section_null hs (by
    filter_upwards [ae_countable_lBad hd hD S pin N hN z] with ω hω
    exact hω.measure_zero _)
  obtain ⟨s, hs0, hsI⟩ := (h1.and (ae_restrict_mem measurableSet_Icc)).exists
  have h2 : P {ω | LBad (D (S.hp pin ω)).toEpigraph N z r} = 0 := by
    rw [measure_lBad_eq hd hD.1.1 S pin N z hr, ← measure_lBad_eq hd hD.1.1 S pin N z (one_pos.trans_le hsI.1)]
    exact hs0
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h2] with ω hω
  rw [innerBad_iff, outerBad_iff]
  exact not_or.1 hω

end NonposCharge.Proofs
