import ConformalDimension.Rooting.Identity

/-!
# The transfer lemma (blueprint C §C.5.1.2, first part; packet PC4a item 3)

* **`ae_rooted_null`**: if `N ⊆ DistRd d` is measurable and `P(h̄ ∈ N) = 0`, then for Lebesgue-a.e. `x`,
  `P(h̄ + αK̄(x,·) ∈ N) = 0` (`K̄(x,·) = insF 1 x`; any `α` with LBM's inputs, `ae_rooted_null_of_subcritical`
  for `0 < α`, `α² < 2d`). Proof: the rooting identity (LBM's `IsNormalizedLGF.lintegral_canonGMC_rooted`) with
  `F(g, x) = 1_N(g)` gives `∫ w_α(x) P(h̄ + αK̄(x,·) ∈ N) dx = E[1_N(h̄) µ(ℝ^d)] = 0` (`0 · ∞ = 0`), and `w_α > 0`.
* **`IsJointField.ae_rooted_null`**: the same for the joint field `(h̄, Y)`: a measurable null set of the pair is null for the
  rooted pair `(h̄ + αK̄(x,·), Y + αc(x))` for a.e. `x` (from `IsJointField.lintegral_canonGMC_rooted`).
* `…_ae_mem` forms: an almost sure measurable property of `h̄` (of `(h̄, Y)`) holds almost surely for the rooted field at
  Lebesgue-a.e. root.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

namespace ConformalDimension.Rooting

open HigherDimLQGMetric LBMHigherDim
open HigherDimLFPP (Rd)

variable {d : ℕ}

/-- A nonnegative function with `∫ w_α f = 0` vanishes Lebesgue-a.e. (`w_α > 0`). -/
theorem ae_eq_zero_of_lintegral_gmcWeight_mul_eq_zero (α : ℝ) {f : Rd d → ℝ≥0∞} (hf : Measurable f)
    (h0 : ∫⁻ x, ENNReal.ofReal (gmcWeight d α x) * f x = 0) : ∀ᵐ x ∂(volume : Measure (Rd d)), f x = 0 := by
  rw [lintegral_eq_zero_iff (f := fun x => ENNReal.ofReal (gmcWeight d α x) * f x)
    ((measurable_gmcWeight d α).ennreal_ofReal.mul hf)] at h0
  filter_upwards [h0] with x hx
  rcases mul_eq_zero.1 hx with h | h
  · exact absurd h (ENNReal.ofReal_pos.2 (gmcWeight_pos d α x)).ne'
  · exact h

/-- **The transfer lemma** (blueprint C §C.5.1.2): a measurable `P`-null set of the normalized field is null for the
rooted field `h̄ + αK̄(x,·)` for Lebesgue-a.e. root `x`. -/
theorem ae_rooted_null (hd : 2 ≤ d) {α : ℝ}
    (hin : CanonIsGMCOfInput.{0} d α) (hfm : CanonFirstMoment d α) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {h : Ω → DistRd d} (hh : IsNormalizedLGF h P) {N : Set (DistRd d)}
    (hN : MeasurableSet N) (h0 : P (h ⁻¹' N) = 0) :
    ∀ᵐ x ∂(volume : Measure (Rd d)), P {ω | h ω + GMCTilings.Normalizer.insF α x ∈ N} = 0 := by
  have hmh : Measurable h := hh.1.measurable
  have hF : Measurable fun p : DistRd d × Rd d => N.indicator (1 : DistRd d → ℝ≥0∞) p.1 :=
    (measurable_one.indicator hN).comp measurable_fst
  have key := hh.lintegral_canonGMC_rooted hd hin hfm hF
  -- the left side vanishes
  have hz : ∀ᵐ ω ∂P, N.indicator (1 : DistRd d → ℝ≥0∞) (h ω) = 0 := by
    have : ∀ᵐ ω ∂P, ω ∉ h ⁻¹' N := measure_eq_zero_iff_ae_notMem.1 h0
    filter_upwards [this] with ω hω
    exact indicator_of_notMem (show h ω ∉ N from hω) _
  have hL : ∫⁻ ω, ∫⁻ z, N.indicator (1 : DistRd d → ℝ≥0∞) (h ω) ∂(canonGMC α (h ω)) ∂P = 0 := by
    refine (lintegral_congr_ae (g := fun _ => (0 : ℝ≥0∞)) ?_).trans lintegral_zero
    filter_upwards [hz] with ω hω
    rw [hω, lintegral_zero]
  rw [hL] at key
  -- the right side
  have hsh : Measurable fun q : Rd d × Ω => h q.2 + GMCTilings.Normalizer.insF α q.1 :=
    GMCTilings.Normalizer.measurable_add_insF hd α (hmh.comp measurable_snd) measurable_fst
  have hm : Measurable fun x : Rd d => ∫⁻ ω, N.indicator (1 : DistRd d → ℝ≥0∞)
      (h ω + GMCTilings.Normalizer.insF α x) ∂P :=
    ((measurable_one.indicator hN).comp hsh).lintegral_prod_right'
  filter_upwards [ae_eq_zero_of_lintegral_gmcWeight_mul_eq_zero α hm key.symm] with x hx
  have hmeas : MeasurableSet {ω | h ω + GMCTilings.Normalizer.insF α x ∈ N} :=
    (GMCTilings.Normalizer.measurable_add_insF hd α hmh measurable_const) hN
  rw [← hx, ← lintegral_indicator_one hmeas]
  rfl

/-- **The transfer lemma, almost-sure form**: a measurable property holding a.s. for `h̄` holds a.s. for the rooted field
`h̄ + αK̄(x,·)`, for Lebesgue-a.e. root `x`. -/
theorem ae_ae_rooted_mem (hd : 2 ≤ d) {α : ℝ}
    (hin : CanonIsGMCOfInput.{0} d α) (hfm : CanonFirstMoment d α) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {h : Ω → DistRd d} (hh : IsNormalizedLGF h P) {G : Set (DistRd d)}
    (hG : MeasurableSet G) (h1 : ∀ᵐ ω ∂P, h ω ∈ G) :
    ∀ᵐ x ∂(volume : Measure (Rd d)), ∀ᵐ ω ∂P, h ω + GMCTilings.Normalizer.insF α x ∈ G := by
  have h0 : P (h ⁻¹' Gᶜ) = 0 := measure_eq_zero_iff_ae_notMem.2 (by
    filter_upwards [h1] with ω hω
    exact fun hc => hc hω)
  filter_upwards [ae_rooted_null hd hin hfm hh hG.compl h0] with x hx
  rw [ae_iff]
  simpa only [mem_compl_iff] using hx

/-- **The transfer lemma, subcritical** (`0 < α`, `α² < 2d`; no input). -/
theorem ae_rooted_null_of_subcritical (hd : 2 ≤ d) {α : ℝ}
    (hα : 0 < α) (hα2 : α ^ 2 < 2 * d) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {h : Ω → DistRd d} (hh : IsNormalizedLGF h P) {N : Set (DistRd d)} (hN : MeasurableSet N)
    (h0 : P (h ⁻¹' N) = 0) :
    ∀ᵐ x ∂(volume : Measure (Rd d)), P {ω | h ω + GMCTilings.Normalizer.insF α x ∈ N} = 0 :=
  ae_rooted_null hd (canonIsGMCOfInput_of_sq_lt_two_mul hd hα hα2) (canonFirstMoment_of_sq_lt_two_mul hd hα2) hh hN h0

section Joint

variable {Ω S : Type*} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → DistRd d} {Y : S → Ω → ℝ}
  {c : S → C(Rd d, ℝ)} {α : ℝ}

/-- **The transfer lemma with additional noise**: a measurable null set of the pair `(h̄, Y)` is null for the rooted pair
`(h̄ + αK̄(x,·), Y + αc(x))`, for Lebesgue-a.e. root `x`. -/
theorem IsJointField.ae_rooted_null (hd : 2 ≤ d) (hin : CanonIsGMCOfInput.{0} d α) (hfm : CanonFirstMoment d α)
    [IsProbabilityMeasure P] (hJ : IsJointField P h Y c) {N : Set (DistRd d × (S → ℝ))} (hN : MeasurableSet N)
    (h0 : P {ω | (h ω, fun s => Y s ω) ∈ N} = 0) :
    ∀ᵐ x ∂(volume : Measure (Rd d)),
      P {ω | (h ω + GMCTilings.Normalizer.insF α x, fun s => Y s ω + α * c s x) ∈ N} = 0 := by
  have hζ := hJ.measurable_jPt
  have hF : Measurable fun p : (DistRd d × (S → ℝ)) × Rd d => N.indicator (1 : DistRd d × (S → ℝ) → ℝ≥0∞) p.1 :=
    (measurable_one.indicator hN).comp measurable_fst
  have key := hJ.lintegral_canonGMC_rooted hd hin hfm hF
  have hz : ∀ᵐ ω ∂P, N.indicator (1 : DistRd d × (S → ℝ) → ℝ≥0∞) (h ω, fun s => Y s ω) = 0 := by
    have : ∀ᵐ ω ∂P, ω ∉ {ω | (h ω, fun s => Y s ω) ∈ N} := measure_eq_zero_iff_ae_notMem.1 h0
    filter_upwards [this] with ω hω
    exact indicator_of_notMem hω _
  have hL : ∫⁻ ω, ∫⁻ z, N.indicator (1 : DistRd d × (S → ℝ) → ℝ≥0∞) (h ω, fun s => Y s ω)
      ∂(canonGMC α (h ω)) ∂P = 0 := by
    refine (lintegral_congr_ae (g := fun _ => (0 : ℝ≥0∞)) ?_).trans lintegral_zero
    filter_upwards [hz] with ω hω
    rw [hω, lintegral_zero]
  rw [hL] at key
  have hsh : Measurable fun q : Rd d × Ω => rootShift α c q.1 (jPt h Y q.2) :=
    (measurable_rootShift hd α c).comp (measurable_fst.prodMk (hζ.comp measurable_snd))
  have hm : Measurable fun x : Rd d => ∫⁻ ω, N.indicator (1 : DistRd d × (S → ℝ) → ℝ≥0∞)
      (rootShift α c x (jPt h Y ω)) ∂P :=
    ((measurable_one.indicator hN).comp hsh).lintegral_prod_right'
  filter_upwards [ae_eq_zero_of_lintegral_gmcWeight_mul_eq_zero α hm key.symm] with x hx
  have hmeas : MeasurableSet {ω | rootShift α c x (jPt h Y ω) ∈ N} :=
    ((measurable_rootShift hd α c).comp (measurable_const.prodMk hζ)) hN
  show P {ω | rootShift α c x (jPt h Y ω) ∈ N} = 0
  rw [← hx, ← lintegral_indicator_one hmeas]
  rfl

/-- **The transfer lemma with additional noise, almost-sure form.** -/
theorem IsJointField.ae_ae_rooted_mem (hd : 2 ≤ d) (hin : CanonIsGMCOfInput.{0} d α) (hfm : CanonFirstMoment d α)
    [IsProbabilityMeasure P] (hJ : IsJointField P h Y c) {G : Set (DistRd d × (S → ℝ))} (hG : MeasurableSet G)
    (h1 : ∀ᵐ ω ∂P, (h ω, fun s => Y s ω) ∈ G) :
    ∀ᵐ x ∂(volume : Measure (Rd d)),
      ∀ᵐ ω ∂P, (h ω + GMCTilings.Normalizer.insF α x, fun s => Y s ω + α * c s x) ∈ G := by
  have h0 : P {ω | (h ω, fun s => Y s ω) ∈ Gᶜ} = 0 := by
    rw [ae_iff] at h1
    simpa only [mem_compl_iff] using h1
  filter_upwards [hJ.ae_rooted_null hd hin hfm hG.compl h0] with x hx
  rw [ae_iff]
  simpa only [mem_compl_iff] using hx

end Joint

end ConformalDimension.Rooting
