import AlmostSureLFPP.ShrLevel
import AlmostSureLFPP.SlfMain

/-!
# Step D1, probability: from separability to the levels `a, b`

For almost every sample only countably many levels are bad, so by Fubini there is one `s ∈ (1,2)` such that almost surely the levels `sa, sb` are good (`exists_scale`). By self-similarity (B0) the levels `a, b` are good for `D_{h'}`, `h'` the zoomed field; `h'` has the law of `h`, and
"good" is an event of the field (`core`).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set
open PositiveQMetric NonposCharge
open HigherDimLFPP.DGZ (cbox obox)
open HigherDimLQGMetric (IsNormalizedLGF normLGFLaw sphereAvg)
open HigherDimLQGMetric.DGZ (lsph)
open scoped ENNReal

namespace AlmostSureLFPP.Shr
open Skel
variable {d : ℕ}

/-- the shell cost under a similarity -/
theorem crossT_sim {F G : Space d × Space d → ℝ≥0∞} {r k : ℝ} (hr : 0 < r) (hk : 0 < k) (h : ∀ x y : Space d, F (0 + r • x, 0 + r • y) = ENNReal.ofReal k * G (x, y)) (α β : ℝ) :
    crossT F (r * α) (r * β) = ENNReal.ofReal k * crossT G α β := by
  have hc : ∀ (t : ℝ) (x : Space d), r • x ∈ cbox 0 (r * t) ↔ x ∈ cbox 0 t := fun t x => forall_congr' fun i => by
    simp only [PiLp.smul_apply, PiLp.zero_apply, sub_zero, smul_eq_mul, abs_mul, abs_of_pos hr, mul_le_mul_iff_right₀ hr]
  have ho : ∀ (t : ℝ) (x : Space d), r • x ∈ obox 0 (r * t) ↔ x ∈ obox 0 t := fun t x => forall_congr' fun i => by
    simp only [PiLp.smul_apply, PiLp.zero_apply, sub_zero, smul_eq_mul, abs_mul, abs_of_pos hr, mul_lt_mul_iff_right₀ hr]
  have hs : ∀ (t : ℝ) (x : Space d), r • x ∈ lsph 0 (r * t) ↔ x ∈ lsph 0 t := fun t x => and_congr (hc t x) (not_congr (ho t x))
  have hi : ∀ x : Space d, r • r⁻¹ • x = x := fun x => smul_inv_smul₀ hr.ne' x
  simp only [zero_add] at h
  have e : ENNReal.ofReal k * crossT G α β = crossT (fun p => ENNReal.ofReal k * G p) α β := (setDist_mul _ (ENNReal.ofReal_pos.2 hk).ne' ENNReal.ofReal_ne_top _ _ _).symm
  rw [e]
  apply le_antisymm
  · exact le_iInf₂ fun x hx => le_iInf₂ fun y hy => (iInf₂_le_of_le _ ((hc _ _).2 hx) (iInf₂_le _ ((hs _ _).2 hy))).trans (h x y).le
  · refine le_iInf₂ fun x hx => le_iInf₂ fun y hy => ?_
    rw [← hi x] at hx ⊢
    rw [← hi y] at hy ⊢
    rw [h]
    exact iInf₂_le_of_le _ ((hc _ _).1 hx) (iInf₂_le (f := fun y _ => ENNReal.ofReal k * G (r⁻¹ • x, y)) _ ((hs _ _).1 hy))

/-- good levels under a similarity -/
theorem Good.zoom {F G : Space d × Space d → ℝ≥0∞} {r k : ℝ} (hr : 0 < r) (hk : 0 < k) (h : ∀ x y : Space d, F (0 + r • x, 0 + r • y) = ENNReal.ofReal k * G (x, y)) {a b : ℝ}
    (hg : Good F (r * a) (r * b)) : Good G a b := by
  have hk0 : ENNReal.ofReal k ≠ 0 := (ENNReal.ofReal_pos.2 hk).ne'
  have h1 : Tendsto (fun δ : ℝ => r * δ) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h2 : Tendsto (fun δ : ℝ => r * δ) (𝓝 0) (𝓝 (r * 0)) := tendsto_id.const_mul r
      rw [mul_zero] at h2
      exact h2.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with δ hδ using mul_pos hr hδ
  have h2 := ENNReal.Tendsto.const_mul (a := (ENNReal.ofReal k)⁻¹) (hg.comp h1) (Or.inr (ENNReal.inv_ne_top.2 hk0))
  have e : ∀ α β, (ENNReal.ofReal k)⁻¹ * crossT F (r * α) (r * β) = crossT G α β := fun α β => by
    rw [crossT_sim hr hk h, ENNReal.inv_mul_cancel_left hk0 ENNReal.ofReal_ne_top]
  rw [e] at h2
  refine h2.congr fun δ => ?_
  simp only [Function.comp_apply]
  rw [← mul_sub, ← mul_add, e]

/-- **Fubini**: some `s ∈ (1,2)` makes `sa, sb` good levels almost surely. -/
theorem exists_scale (hd : 0 < d) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {D : Ω → LSCMetric (Space d)} (hm : ∀ a b : ℝ, Measurable fun ω => crossT (D ω) a b)
    (hL : ∀ᵐ ω ∂P, (D ω).toExtMetric.IsLength) (hE : ∀ᵐ ω ∂P, Continuous (D ω).toExtMetric.val) (hS : ∀ᵐ ω ∂P, Sep (D ω).toExtMetric) {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∃ s : ℝ, 0 < s ∧ ∀ᵐ ω ∂P, Good (D ω) (s * a) (s * b) := by
  have hb := ha.trans hab
  have hB : MeasurableSet {x : ℝ × Ω | up (D x.2) (x.1 * a) (x.1 * b) ≤ lo (D x.2) (x.1 * a) (x.1 * b)} := measurableSet_le (measurable_up hm a b) (measurable_lo hm a b)
  have h1 : ∀ᵐ ω ∂P, ∀ᵐ s ∂(volume.restrict (Ioo (1 : ℝ) 2)), up (D ω) (s * a) (s * b) ≤ lo (D ω) (s * a) (s * b) := by
    filter_upwards [hL, hE, hS] with ω h2 h3 h4
    have hc := countable_badLev h4
    have ka := (hc.preimage_of_injOn (f := fun s : ℝ => s * a) (mul_left_injective₀ ha.ne').injOn).ae_notMem (volume.restrict (Ioo (1 : ℝ) 2))
    have kb := (hc.preimage_of_injOn (f := fun s : ℝ => s * b) (mul_left_injective₀ hb.ne').injOn).ae_notMem (volume.restrict (Ioo (1 : ℝ) 2))
    filter_upwards [ka, kb, ae_restrict_mem measurableSet_Ioo] with s h5 h6 h7
    have hs : 0 < s := one_pos.trans h7.1
    have h8 : s * a < s * b := mul_lt_mul_of_pos_left hab hs
    rw [lo_eq hd h2 h3 (mul_pos hs ha) h8]
    exact (good_iff h2 h3 (mul_pos hs ha) h8).1 (good_of_notMem hd h2 h3 (mul_pos hs ha) h8 h5 h6)
  have h2 := (Measure.ae_ae_comm (p := fun s ω => up (D ω) (s * a) (s * b) ≤ lo (D ω) (s * a) (s * b)) hB).2 h1
  have : (ae (volume.restrict (Ioo (1 : ℝ) 2))).NeBot := ae_restrict_neBot.2 (by simp)
  obtain ⟨s, h3, h4⟩ := (h2.and (ae_restrict_mem measurableSet_Ioo)).exists
  have hs : 0 < s := one_pos.trans h4.1
  refine ⟨s, hs, ?_⟩
  filter_upwards [h3, hL, hE] with ω h5 h6 h7
  have h8 : s * a < s * b := mul_lt_mul_of_pos_left hab hs
  rw [lo_eq hd h6 h7 (mul_pos hs ha) h8] at h5
  exact (good_iff h6 h7 (mul_pos hs ha) h8).2 h5

/-- "good levels" as an event of the metric -/
def GoodE (D : LSCMetric (Space d)) (a b : ℝ) : Prop := up D (1 * a) (1 * b) ≤ lo D (1 * a) (1 * b)

theorem goodE_iff (hd : 0 < d) {D : LSCMetric (Space d)} (hL : D.toExtMetric.IsLength) (hc : Continuous D.toExtMetric.val) {a b : ℝ} (ha : 0 < a) (hab : a < b) : GoodE D a b ↔ Good D a b := by
  rw [GoodE, one_mul, one_mul, lo_eq hd hL hc ha hab, good_iff hL hc ha hab]

theorem measurableSet_goodE {Ω : Type*} [MeasurableSpace Ω] {D : Ω → LSCMetric (Space d)} (hm : ∀ a b : ℝ, Measurable fun ω => crossT (D ω) a b) (a b : ℝ) : MeasurableSet {ω | GoodE (D ω) a b} :=
  have hB : MeasurableSet {x : ℝ × Ω | up (D x.2) (x.1 * a) (x.1 * b) ≤ lo (D x.2) (x.1 * a) (x.1 * b)} := measurableSet_le (measurable_up hm a b) (measurable_lo hm a b)
  have hf : Measurable fun ω : Ω => ((1 : ℝ), ω) := measurable_prodMk_left
  hf hB

/-- an event of the field which is almost sure for one normalized field is almost sure for every other -/
theorem ae_transfer (hd : 2 ≤ d) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h h' : Ω → Distribution d} (hh : IsNormalizedLGF h P) (hh' : IsNormalizedLGF h' P) {A : Set (Distribution d)} (hA : MeasurableSet A)
    (H : ∀ᵐ ω ∂P, h' ω ∈ A) : ∀ᵐ ω ∂P, h ω ∈ A := by
  have h1 := (ae_map_iff (p := fun g => g ∈ A) hh'.1.measurable.aemeasurable hA).2 H
  rw [ST.map_eq_normLGFLaw hd hh', ← ST.map_eq_normLGFLaw hd hh] at h1
  exact (ae_map_iff (p := fun g => g ∈ A) hh.1.measurable.aemeasurable hA).1 h1

theorem measurable_cross {ψ q : ℝ} {D : Distribution d → LSCMetric (Space d)} (hD : IsLQGMetric ψ q D) (u v : ℝ) : Measurable fun g => crossT (D g) u v :=
  Nzr.measurable_setDist hD (isCompact_cbox _ _) (isCompact_lsph _ _)

/-- **D1 from separability**, every LQG metric, every `q`. -/
theorem core (hd : 2 ≤ d) {ψ q : ℝ} {D : Distribution d → LSCMetric (Space d)} (hD : IsLQGMetric ψ q D) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Distribution d) (hh : IsNormalizedLGF h P)
    (hS : ∀ᵐ ω ∂P, Sep (D (h ω)).toExtMetric) {a b : ℝ} (ha : 0 < a) (hab : a < b) : ∀ᵐ ω ∂P, Good (D (h ω)) a b := by
  have : NeZero d := ⟨by omega⟩
  have hd0 : 0 < d := by omega
  obtain ⟨s, hs, h1⟩ := exists_scale (D := fun ω => D (h ω)) hd0 (fun u v => (measurable_cross hD u v).comp hh.1.measurable) (ST.ae_isLength hD P h hh) (Nzr.ae_continuous_val P h hD hh) hS ha hab
  obtain ⟨W', -, -, -, h2⟩ := Slf.self_similar hd P (World.field h hh) 0 ⟨s, hs⟩
  have hh' := W'.isNormalizedLGF
  have h3 : ∀ᵐ ω ∂P, W'.h ω ∈ {g | GoodE (D g) a b} := by
    filter_upwards [h1, h2 ψ q D hD, ST.ae_isLength hD P W'.h hh', Nzr.ae_continuous_val P W'.h hD hh'] with ω h4 h5 h6 h7
    exact (goodE_iff hd0 h6 h7 ha hab).2 (Good.zoom hs (mul_pos (Real.rpow_pos_of_pos hs _) (Real.exp_pos _)) h5 h4)
  filter_upwards [ae_transfer hd hh hh' (measurableSet_goodE (measurable_cross hD) a b) h3, ST.ae_isLength hD P h hh, Nzr.ae_continuous_val P h hD hh] with ω h5 h6 h7
  exact (goodE_iff hd0 h6 h7 ha hab).1 h5

end AlmostSureLFPP.Shr
