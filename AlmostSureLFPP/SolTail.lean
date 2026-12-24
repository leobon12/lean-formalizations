import AlmostSureLFPP.SolGeo
import AlmostSureLFPP.NzrMetric
import AlmostSureLFPP.StatementCheckField
import AlmostSureLFPP.StatementCheckMetric

/-!
# Step B4a (solid sets), part 3: the random unit

The unit factor `c` of a good level is free in `Tst.At`. It is bounded through `D` itself: the unit of `D` is at most `Λ` times the crossing cost of the shell, and this is at most the distance of two balls inside and outside of the shell. The distance of the balls is a random variable which is finite almost surely, and its law
is the same in all worlds. So one bound holds for finitely many shells off a small probability.

* `exists_tail`: a finite random variable is bounded off a small probability.
* `bd z r g`: the distance of the two balls for `D g`; `exists_bound`: one bound for finitely many shells and all pinned fields.
* `cross_le`: the crossing cost of the shell is at most `bd`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology PositiveQMetric NonposCharge NonposCharge.Proofs
open HigherDimLFPP.DGZ (cbox obox)
open HigherDimLQGMetric.DGZ (lsph)
open HigherDimLQGMetric (IsNormalizedLGF normLGFLaw)
open AlmostSureLFPP.Skel
open LQGMetric.MetricGeometry
open scoped ENNReal

namespace AlmostSureLFPP.Sol
variable {d : ℕ}

theorem exists_tail {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] {X : Ω → ℝ≥0∞} (hX : AEMeasurable X μ) (hf : ∀ᵐ ω ∂μ, X ω < ∞) {p : ℝ≥0∞} (hp : 0 < p) :
    ∃ H : ℕ, μ {ω | (H : ℝ≥0∞) < X ω} ≤ p := by
  have h1 : Tendsto (fun n : ℕ => μ {ω | (n : ℝ≥0∞) < X ω}) atTop (𝓝 (μ (⋂ n : ℕ, {ω | (n : ℝ≥0∞) < X ω}))) :=
    tendsto_measure_iInter_atTop (fun n => nullMeasurableSet_lt aemeasurable_const hX) (fun m n hmn ω (hω : (n : ℝ≥0∞) < X ω) => lt_of_le_of_lt (by exact_mod_cast hmn) hω) ⟨0, measure_ne_top _ _⟩
  have h2 : μ (⋂ n : ℕ, {ω | (n : ℝ≥0∞) < X ω}) = 0 := by
    refine measure_mono_null (fun ω hω => ?_) (ae_iff.1 hf)
    intro hlt
    obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt hlt.ne
    exact absurd (mem_iInter.1 hω n) (not_lt.2 hn.le)
  rw [h2] at h1
  exact ((h1.eventually (Iio_mem_nhds hp)).mono fun n hn => le_of_lt hn).exists

/-- a point outside `Q_{2r}(z)` -/
def far (z : Space d) (r : ℝ) : Space d := z + WithLp.toLp 2 fun _ => 3 * r

/-- the distance of a ball inside `A_r(z)` and a ball outside -/
def bd (D : Distribution d → LSCMetric (Space d)) (z : Space d) (r : ℝ) (g : Distribution d) : ℝ≥0∞ :=
  setDist (D g) (Metric.closedBall z (r / 2)) (Metric.closedBall (far z r) (r / 2))

theorem ball_coord {x z : Space d} {r : ℝ} (h : x ∈ Metric.closedBall z r) (i : Fin d) : |x i - z i| ≤ r := by
  have h1 := norm_coord_le (x - z) i
  rw [PiLp.sub_apply] at h1
  exact h1.trans (by simpa [dist_eq_norm] using h)

variable {ψ q : ℝ} {D : Distribution d → LSCMetric (Space d)}

theorem ae_bd_lt_top (hd : 1 ≤ d) (hD : IsLQGMetric ψ q D) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {h : Ω → Distribution d} (hh : IsNormalizedLGF h P) (z : Space d) {r : ℝ} (hr : 0 < r) :
    ∀ᵐ ω ∂P, bd D z r (h ω) < ∞ := by
  have hdis : Disjoint (Metric.closedBall z (r / 2)) (Metric.closedBall (far z r) (r / 2)) := disjoint_left.2 fun x h1 h2 => by
    have h3 := abs_le.1 (ball_coord h1 ⟨0, hd⟩); have h4 := abs_le.1 (ball_coord h2 ⟨0, hd⟩)
    simp only [far, PiLp.add_apply] at h4
    linarith [h3.1, h3.2, h4.1, h4.2]
  filter_upwards [Nzr.ae_exists_balls P h hD hh (U := ⊤) (by simpa using isConnected_univ) (half_pos hr) (half_pos hr) (subset_univ _) (subset_univ _) hdis, ST.ae_isLength hD P h hh] with ω hω hl
  obtain ⟨x, hx, y, hy, hxy⟩ := hω
  rw [TopologicalSpace.Opens.coe_top, ST.intDist_univ hl] at hxy
  exact ((iInf₂_le x hx).trans (iInf₂_le y hy)).trans_lt hxy

/-- **One bound for finitely many shells**, for all pinned fields. -/
theorem exists_bound (hd : 2 ≤ d) (hD : IsLQGMetric ψ q D) (A : Set (Space d × ℝ)) (hA : A.Finite) (hr : ∀ a ∈ A, 0 < a.2) {p : ℝ} (hp : 0 < p) :
    ∃ X : ℝ, 0 < X ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Distribution d), IsNormalizedLGF h P →
      P {ω | ∃ a ∈ A, ENNReal.ofReal X < bd D a.1 a.2 (h ω)} ≤ ENNReal.ofReal p := by
  obtain ⟨Ω₀, _, P₀, _, h₀, hh₀⟩ := ST.exists_isNormalizedLGF hd
  have hm : ∀ a : Space d × ℝ, Measurable (bd D a.1 a.2) := fun a => Nzr.measurable_setDist hD (isCompact_closedBall _ _) (isCompact_closedBall _ _)
  have hmS : ∀ a : Space d × ℝ, ∀ H : ℕ, MeasurableSet {g | (H : ℝ≥0∞) < bd D a.1 a.2 g} := fun a H => measurableSet_lt measurable_const (hm a)
  set n := hA.toFinset.card
  have hp' : 0 < ENNReal.ofReal (p / (n + 1)) := ENNReal.ofReal_pos.2 (by positivity)
  have h1 : ∀ a : Space d × ℝ, ∃ H : ℕ, a ∈ A → normLGFLaw d {g | (H : ℝ≥0∞) < bd D a.1 a.2 g} ≤ ENNReal.ofReal (p / (n + 1)) := fun a => by
    by_cases ha : a ∈ A
    · obtain ⟨H, hH⟩ := exists_tail (μ := P₀) ((hm a).comp hh₀.1.measurable).aemeasurable (ae_bd_lt_top (by omega) hD P₀ hh₀ a.1 (hr a ha)) hp'
      refine ⟨H, fun _ => ?_⟩
      rw [← ST.map_eq_normLGFLaw hd hh₀, Measure.map_apply hh₀.1.measurable (hmS a H)]
      exact hH
    · exact ⟨0, fun h => absurd h ha⟩
  choose H hH using h1
  have hHle : ∀ a ∈ A, H a ≤ ∑ a ∈ hA.toFinset, H a := fun a ha => Finset.single_le_sum (f := H) (fun _ _ => Nat.zero_le _) (hA.mem_toFinset.2 ha)
  refine ⟨(∑ a ∈ hA.toFinset, H a : ℕ) + 1, by positivity, fun {Ω} _ P _ h hh => ?_⟩
  calc P {ω | ∃ a ∈ A, ENNReal.ofReal ((∑ a ∈ hA.toFinset, H a : ℕ) + 1) < bd D a.1 a.2 (h ω)}
      ≤ P (⋃ a ∈ hA.toFinset, h ⁻¹' {g | (H a : ℝ≥0∞) < bd D a.1 a.2 g}) := measure_mono fun ω ⟨a, ha, hω⟩ => by
        refine mem_iUnion₂.2 ⟨a, hA.mem_toFinset.2 ha, lt_of_le_of_lt ?_ hω⟩
        rw [← ENNReal.ofReal_natCast]
        refine ENNReal.ofReal_le_ofReal ?_
        have : (H a : ℝ) ≤ ((∑ a ∈ hA.toFinset, H a : ℕ) : ℝ) := by exact_mod_cast hHle a ha
        linarith
    _ ≤ ∑ a ∈ hA.toFinset, P (h ⁻¹' {g | (H a : ℝ≥0∞) < bd D a.1 a.2 g}) := measure_biUnion_finset_le _ _
    _ ≤ ∑ _a ∈ hA.toFinset, ENNReal.ofReal (p / (n + 1)) := Finset.sum_le_sum fun a ha => by
        rw [← Measure.map_apply hh.1.measurable (hmS a _), ST.map_eq_normLGFLaw hd hh]
        exact hH a (hA.mem_toFinset.1 ha)
    _ ≤ ENNReal.ofReal p := by
        rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [mul_div_assoc', div_le_iff₀ (by positivity)]
        change (n : ℝ) * p ≤ _
        nlinarith

/-- The crossing cost of the shell is at most the distance of the balls. -/
theorem cross_le (hd : 1 ≤ d) {g : Distribution d} (hl : (D g).toExtMetric.IsLength) (hc : EucCont (D g).toExtMetric) (z : Space d) {r : ℝ} (hr : 0 < r) :
    intSetDist (D g).toExtMetric (shl z r) (lsph z r) (lsph z (2 * r)) ≤ bd D z r g := by
  refine le_iInf₂ fun x hx => le_iInf₂ fun y hy => ?_
  refine le_of_forall_gt fun c hc' => ?_
  have h1 : NonposCharge.intDist (D g).toExtMetric univ x y < c := (ST.intDist_univ hl x y).trans_lt hc'
  obtain ⟨Q, l, h2, -, h4, h5, h6⟩ := exists_curve h1
  obtain ⟨u, v, hu, huv, hv, hA⟩ := exists_arm hc h2 (ne_top_of_lt h6) hr (z := z) (fun i => by rw [h4]; exact (ball_coord hx i).trans_lt (by linarith)) fun h => by
    have h7 := abs_lt.1 (h ⟨0, hd⟩)
    have h8 := abs_le.1 (ball_coord hy ⟨0, hd⟩)
    rw [h5] at h7
    simp only [far, PiLp.add_apply] at h8
    linarith [h7.1, h7.2, h8.1, h8.2]
  exact (((iInf₂_le (Q u) hA.left).trans (iInf₂_le (Q v) hA.right)).trans (NonposCharge.Proofs.intDist_le_len hA.curve hA.mapsTo)).trans_lt ((Bind.len_mono _ Q hu hv).trans_lt h6)

end AlmostSureLFPP.Sol
