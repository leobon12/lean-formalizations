import PositiveQMetric.Bridges.IndepArrayBlocks
import PositiveQMetric.Bridges.IndepTransport
import PositiveQMetric.S12.RationalReconstruction

/-!
# INDEP-1: scale invariance of the intrinsic test and of the rational envelope

The mixed-success test of `IndepIntrinsic` is invariant under multiplying all three local data
by one positive finite constant (`intrinsicSuccess_smul_iff`), and S12's relative rational
envelope commutes with such a constant (`rationalEnvelope_const_mul`). These are the two algebraic
facts behind "the field modulo constants": the local codes of the recentred field decode to
`e^{-ξ c}` times the actual internal metrics, with an unknown random constant `c`, and the test
does not see it.

`internalEDist_toFin` transports internal distances between S14's carrier `Fin d → ℝ` and
`Space d`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
open LQGMetric.MetricGeometry

namespace PositiveQMetric.Bridges

open S14

variable {d : ℕ}

/-! ### The intrinsic test under a common constant -/

/-- A rational speed bound survives multiplication of the metric by a finite constant. -/
theorem metricSpeedBound_const_mul {δ : (Fin d → ℝ) → (Fin d → ℝ) → ℝ≥0∞} {μ : ℝ≥0∞}
    (hμ : μ ≠ ⊤) {P : ℝ → (Fin d → ℝ)} {N : ℕ}
    (h : Appendix.MetricSpeedBound δ P (N : ℝ≥0) 0 1) :
    ∃ N' : ℕ, Appendix.MetricSpeedBound (fun x y => μ * δ x y) P (N' : ℝ≥0) 0 1 := by
  obtain ⟨M, hM⟩ := exists_nat_ge μ.toReal
  refine ⟨M * N, fun s hs t ht => ?_⟩
  have h1 := h s hs t ht
  have hμr : μ = ENNReal.ofReal μ.toReal := (ENNReal.ofReal_toReal hμ).symm
  calc μ * δ (P s) (P t) ≤ μ * ENNReal.ofReal ((N : ℝ≥0) * dist s t) := mul_le_mul' le_rfl h1
    _ = ENNReal.ofReal (μ.toReal * ((N : ℝ) * dist s t)) := by
        rw [hμr, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.toReal_ofReal
          ENNReal.toReal_nonneg]
        rfl
    _ ≤ ENNReal.ofReal (((M * N : ℕ) : ℝ≥0) * dist s t) := by
        apply ENNReal.ofReal_le_ofReal
        push_cast
        have hN : (0 : ℝ) ≤ (N : ℝ) * dist s t := by positivity
        nlinarith

/-- The arm test is invariant under a positive finite constant. -/
theorem armOK_const_mul_iff {δ : (Fin d → ℝ) → (Fin d → ℝ) → ℝ≥0∞} {μ : ℝ≥0∞}
    (h0 : μ ≠ 0) (ht : μ ≠ ⊤) {z : Fin d → ℝ} {r : ℝ} {P : ArmCodeSpace d} :
    ArmOK (fun x y => μ * δ x y) z r P ↔ ArmOK δ z r P := by
  constructor
  · rintro ⟨⟨h0P, h1P, N, hN⟩, hb⟩
    obtain ⟨N', hN'⟩ := metricSpeedBound_const_mul (μ := μ⁻¹) (ENNReal.inv_ne_top.mpr h0) hN
    refine ⟨⟨h0P, h1P, N', ?_⟩, hb⟩
    intro s hs t ht'
    have := hN' s hs t ht'
    simp only at this
    rwa [ENNReal.inv_mul_cancel_left h0 ht] at this
  · rintro ⟨⟨h0P, h1P, N, hN⟩, hb⟩
    obtain ⟨N', hN'⟩ := metricSpeedBound_const_mul ht hN
    exact ⟨⟨h0P, h1P, N', hN'⟩, hb⟩

theorem armLen_const_mul (δ : (Fin d → ℝ) → (Fin d → ℝ) → ℝ≥0∞) (μ : ℝ≥0∞)
    (P : ArmCodeSpace d) : armLen (fun x y => μ * δ x y) P = μ * armLen δ P := by
  unfold armLen HigherDimLQGMetric.curveLengthWith
  exact HigherDimLQGMetric.partitionSup_const_mul μ _ 0 1

theorem eKlim_const_mul (eK : ℕ → ℕ → (Fin d → ℝ) → (Fin d → ℝ) → ℝ≥0∞) (μ : ℝ≥0∞)
    (j : ℕ) (x y : Fin d → ℝ) :
    eKlim (fun j n x y => μ * eK j n x y) j x y = μ * eKlim eK j x y := by
  unfold eKlim
  rw [ENNReal.mul_iSup]

theorem sepPen_eq_const_mul {μ : ℝ≥0∞} (h0 : μ ≠ 0) (n : ℕ) (x y : Fin d → ℝ) :
    μ * sepPen n x y = sepPen n x y := by
  unfold sepPen
  split_ifs
  · exact ENNReal.mul_top h0
  · exact mul_zero μ

/-- **The intrinsic test is invariant under one positive finite constant.** -/
theorem intrinsicSuccess_const_mul_iff {dA eA : (Fin d → ℝ) → (Fin d → ℝ) → ℝ≥0∞}
    {eK : ℕ → ℕ → (Fin d → ℝ) → (Fin d → ℝ) → ℝ≥0∞} {μ : ℝ≥0∞} (h0 : μ ≠ 0) (ht : μ ≠ ⊤)
    {ε A C : ℝ} {z : Fin d → ℝ} {r : ℝ} :
    IntrinsicSuccess (fun x y => μ * dA x y) (fun x y => μ * eA x y)
      (fun j n x y => μ * eK j n x y) ε A C z r ↔ IntrinsicSuccess dA eA eK ε A C z r := by
  have h1 : ∀ a b c : ℝ≥0∞, μ * a < ENNReal.ofReal ε * (μ * b) + ENNReal.ofReal A * (μ * c) ↔
      a < ENNReal.ofReal ε * b + ENNReal.ofReal A * c := by
    intro a b c
    rw [show ENNReal.ofReal ε * (μ * b) + ENNReal.ofReal A * (μ * c) =
      μ * (ENNReal.ofReal ε * b + ENNReal.ofReal A * c) by ring]
    exact ENNReal.mul_lt_mul_iff_right h0 ht
  have h2 : ∀ a c : ℝ≥0∞, ∀ (n : ℕ) (q x : Fin d → ℝ),
      μ * a + sepPen n q x < ENNReal.ofReal A * (μ * c) ↔
        a + sepPen n q x < ENNReal.ofReal A * c := by
    intro a c n q x
    have e1 : μ * a + sepPen n q x = μ * (a + sepPen n q x) := by
      rw [mul_add, sepPen_eq_const_mul h0 n q x]
    rw [e1, show ENNReal.ofReal A * (μ * c) = μ * (ENNReal.ofReal A * c) by ring]
    exact ENNReal.mul_lt_mul_iff_right h0 ht
  unfold IntrinsicSuccess
  simp only [armOK_const_mul_iff h0 ht, armLen_const_mul, eKlim_const_mul, h1, h2]

/-! ### The rational envelope under a constant -/

theorem rationalEnvelope_const_mul {U : Set (Space d)} (f : U × U → ℝ≥0∞) {μ : ℝ≥0∞}
    (h0 : μ ≠ 0) (ht : μ ≠ ⊤) (w : U × U) :
    rationalEnvelope U (fun v => μ * f v) w = μ * rationalEnvelope U f w := by
  unfold rationalEnvelope
  simp only [ENNReal.mul_iSup, ENNReal.mul_iInf_of_ne h0 ht]

/-! ### Internal distances on the two carriers -/

/-- Internal distances of `toFin M` on `O` are those of `M` on the image of `O`. -/
theorem internalEDist_toFin (M : LSCMetric (Space d)) (O : Set (Fin d → ℝ))
    (x y : Fin d → ℝ) :
    internalEDist ((LSCMetric.toFin M).toExtMetric.pt '' O)
        ((LSCMetric.toFin M).toExtMetric.pt x) ((LSCMetric.toFin M).toExtMetric.pt y) =
      internalEDist (M.toExtMetric.pt '' (coordEquiv d '' O))
        (M.toExtMetric.pt (coordEquiv d x)) (M.toExtMetric.pt (coordEquiv d y)) := by
  have h := internalEDist_image_of_edist_eq
    (X := (LSCMetric.toFin M).toExtMetric.Space) (Z := M.toExtMetric.Space)
    (coordEquiv d) one_ne_zero ENNReal.one_ne_top (fun a b => (one_mul _).symm)
    ((LSCMetric.toFin M).toExtMetric.pt '' O) x y
  rw [one_mul] at h
  convert h.symm using 2
  all_goals first
    | rfl
    | (ext u
       simp only [mem_image]
       constructor <;> rintro ⟨a, ⟨o, ho, rfl⟩, rfl⟩ <;> exact ⟨_, ⟨o, ho, rfl⟩, rfl⟩)

end PositiveQMetric.Bridges

#print axioms PositiveQMetric.Bridges.intrinsicSuccess_const_mul_iff
#print axioms PositiveQMetric.Bridges.rationalEnvelope_const_mul
#print axioms PositiveQMetric.Bridges.internalEDist_toFin
