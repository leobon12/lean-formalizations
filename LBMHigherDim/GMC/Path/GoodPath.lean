import LBMHigherDim.GMC.Path.Annealed

/-!
# Good paths: first moments on all intervals and the Campbell rectangles (blueprint L1, Props L1.13, L1.14 (b))

For a good path `b` (`IsGoodPath`, which holds `P_x`-a.s. for every `x`):
* `IsGoodPath.lintegral_clockInt_Ioc`: `E[F_g(hi) − F_g(lo)] = ∫_{lo}^{hi} w_α(b_t) dt` for all `0 ≤ lo ≤ hi` (the pieces of
  `(0, n+1]` each satisfy Fatou's inequality and their sum is an equality);
* **`IsGoodPath.lintegral_cylF_mul_clockInt`**: `E[f((g,φ)_{φ∈J}) (F_g(hi) − F_g(lo))] =
  ∫_{lo}^{hi} w_α(b_t) E f((g + αK(b_t,·), φ)_{φ∈J}) dt` for bounded continuous `f`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal NNReal BoundedContinuousFunction

namespace LBMHigherDim

open BouRabeeGwynne ParameterizedWalk HigherDimLQGMetric
open HigherDimLFPP (Rd)

variable {d : ℕ} {α : ℝ}

theorem indicator_one_eq_ofReal (a b t : ℝ) :
    (Ioc a b).indicator (1 : ℝ → ℝ≥0∞) t = ENNReal.ofReal ((Ioc a b).indicator (fun _ => (1 : ℝ)) t) := by
  by_cases ht : t ∈ Ioc a b <;> simp [ht]

theorem indicator_one_le (a b t : ℝ) : (Ioc a b).indicator (1 : ℝ → ℝ≥0∞) t ≤ 1 := by
  by_cases ht : t ∈ Ioc a b <;> simp [ht]

theorem measurable_indicator_one (a b : ℝ) : Measurable ((Ioc a b).indicator (1 : ℝ → ℝ≥0∞)) :=
  measurable_one.indicator measurableSet_Ioc

/-- On `Λ`, the interval integrals of the approximating clocks converge to those of the LBM clock. -/
theorem tendsto_approxInt_Ioc (hd : 2 ≤ d) {g : DistRd d} {b : BrownianPath d}
    (hb : GMCTilings.ClockExists (canonGMC α g) b) (lo hi : ℝ) :
    Tendsto (fun k => approxInt α b ((Ioc lo hi).indicator 1) k g) atTop
      (𝓝 (clockInt α b ((Ioc lo hi).indicator 1) g)) := by
  rcases lt_or_ge lo hi with h | h
  · have := isLocallyFiniteMeasure_canonGMC hd α g
    have ht := PCAF.tendsto_lintegral_clockMeasure hb (c := fun _ => (1 : ℝ)) continuous_const
      (fun _ => zero_le_one) h
    simp_rw [approxInt, clockInt, indicator_one_eq_ofReal]
    exact ht
  · have he : Ioc lo hi = ∅ := Ioc_eq_empty (not_lt.2 h)
    simp [approxInt, clockInt, he]

theorem aemeasurable_clockInt (hd : 2 ≤ d) {b : BrownianPath d} (hb : IsGoodPath α b) (lo hi : ℝ) :
    AEMeasurable (clockInt α b ((Ioc lo hi).indicator 1)) (normLGFLaw d) :=
  aemeasurable_of_tendsto_metrizable_ae' (fun k => (measurable_approxInt hd b (measurable_indicator_one lo hi) k).aemeasurable)
    (hb.clockExists.mono fun g hg => tendsto_approxInt_Ioc hd hg lo hi)

theorem IsGoodPath.lintegral_clockInt_Ioc_le (hd : 2 ≤ d) (hin : CanonIsGMCOfInput.{0} d α)
    (hfm : CanonFirstMoment d α) {b : BrownianPath d} (hb : IsGoodPath α b) (lo hi : ℝ) :
    ∫⁻ g, clockInt α b ((Ioc lo hi).indicator 1) g ∂(normLGFLaw d) ≤
      ∫⁻ t in Ioi (0 : ℝ), (Ioc lo hi).indicator 1 t * ENNReal.ofReal (gmcWeight d α (b t.toNNReal)) :=
  lintegral_clockInt_le hd hin hfm b (measurable_indicator_one lo hi) ENNReal.one_ne_top (indicator_one_le lo hi)
    (T := hi) (fun t ht => indicator_of_notMem (fun h => absurd h.2 (not_le.2 ht)) _)
    (hb.clockExists.mono fun g hg => tendsto_approxInt_Ioc hd hg lo hi)

/-- Three-term cancellation in `ℝ≥0∞`. -/
theorem eq_of_le_of_add_add_eq {a b c a' b' c' : ℝ≥0∞} (ha : a ≤ a') (hb : b ≤ b') (hc : c ≤ c')
    (h : a + b + c = a' + b' + c') (hfin : a' + b' + c' ≠ ⊤) : b = b' := by
  refine le_antisymm hb (not_lt.1 fun hlt => ?_)
  have ha' : a' ≠ ⊤ := fun h' => hfin (by simp [h'])
  have hc' : c' ≠ ⊤ := fun h' => hfin (by simp [h'])
  have : a + b + c < a' + b' + c' :=
    calc a + b + c ≤ a' + b + c' := by gcongr
      _ < a' + b' + c' := ENNReal.add_lt_add_right hc' (ENNReal.add_lt_add_left ha' hlt)
  exact absurd h (ne_of_lt this)

theorem indicator_Ioc_split {lo hi N : ℝ} (hlo : 0 ≤ lo) (hlh : lo ≤ hi) (hhN : hi ≤ N) (t : ℝ) :
    (Ioc (0 : ℝ) N).indicator (1 : ℝ → ℝ≥0∞) t = (Ioc (0 : ℝ) lo).indicator 1 t + (Ioc lo hi).indicator 1 t +
      (Ioc hi N).indicator 1 t := by
  by_cases h1 : t ≤ 0
  · have : t ∉ Ioc (0 : ℝ) N := fun h => absurd h.1 (not_lt.2 h1)
    have : t ∉ Ioc (0 : ℝ) lo := fun h => absurd h.1 (not_lt.2 h1)
    have : t ∉ Ioc lo hi := fun h => absurd (h.1.trans_le' hlo) (not_lt.2 h1)
    have : t ∉ Ioc hi N := fun h => absurd (h.1.trans_le' (hlo.trans hlh)) (not_lt.2 h1)
    simp_all
  rw [not_le] at h1
  by_cases h2 : t ≤ lo
  · simp [indicator, h1, h2, h2.trans hlh, (h2.trans hlh).trans hhN, not_lt.2 h2, not_lt.2 (h2.trans hlh)]
  rw [not_le] at h2
  by_cases h3 : t ≤ hi
  · simp [indicator, h1, h2, h3, h3.trans hhN, not_le.2 h2, not_lt.2 h3]
  rw [not_le] at h3
  by_cases h4 : t ≤ N
  · simp [indicator, h1, h2, h3, h4, not_le.2 h2, not_le.2 h3]
  · rw [not_le] at h4
    simp [indicator, h1, h2, h3, not_le.2 h4, not_le.2 h2, not_le.2 h3]

/-- **The per-path first moment on every interval** (Prop L1.14 (b)). -/
theorem IsGoodPath.lintegral_clockInt_Ioc (hd : 2 ≤ d) (hin : CanonIsGMCOfInput.{0} d α)
    (hfm : CanonFirstMoment d α) {b : BrownianPath d} (hb : IsGoodPath α b) {lo hi : ℝ} (hlo : 0 ≤ lo)
    (hlh : lo ≤ hi) :
    ∫⁻ g, clockInt α b ((Ioc lo hi).indicator 1) g ∂(normLGFLaw d) =
      ∫⁻ t in Ioi (0 : ℝ), (Ioc lo hi).indicator 1 t * ENNReal.ofReal (gmcWeight d α (b t.toNNReal)) := by
  set n : ℕ := ⌈hi⌉₊
  have hhN : hi ≤ (n : ℝ) + 1 := (Nat.le_ceil hi).trans (by linarith)
  set N : ℝ := (n : ℝ) + 1
  have hsplit := indicator_Ioc_split hlo hlh hhN
  have hw : Measurable fun t : ℝ => ENNReal.ofReal (gmcWeight d α (b t.toNNReal)) :=
    (measurable_gmcWeight d α).ennreal_ofReal.comp (b.continuous.comp continuous_real_toNNReal).measurable
  -- the left side splits
  have hL : ∀ g, clockInt α b ((Ioc (0 : ℝ) N).indicator 1) g = clockInt α b ((Ioc (0 : ℝ) lo).indicator 1) g +
      clockInt α b ((Ioc lo hi).indicator 1) g + clockInt α b ((Ioc hi N).indicator 1) g := by
    intro g
    simp only [clockInt]
    simp_rw [hsplit]
    have hm12 : Measurable fun t : ℝ => (Ioc (0 : ℝ) lo).indicator (1 : ℝ → ℝ≥0∞) t + (Ioc lo hi).indicator 1 t :=
      (measurable_indicator_one _ _).add (measurable_indicator_one _ _)
    rw [lintegral_add_left hm12, lintegral_add_left (measurable_indicator_one _ _)]
  have hLint : ∫⁻ g, clockInt α b ((Ioc (0 : ℝ) N).indicator 1) g ∂(normLGFLaw d) =
      ∫⁻ g, clockInt α b ((Ioc (0 : ℝ) lo).indicator 1) g ∂(normLGFLaw d) +
      ∫⁻ g, clockInt α b ((Ioc lo hi).indicator 1) g ∂(normLGFLaw d) +
      ∫⁻ g, clockInt α b ((Ioc hi N).indicator 1) g ∂(normLGFLaw d) := by
    simp_rw [hL]
    have hm12 : AEMeasurable (fun g => clockInt α b ((Ioc (0 : ℝ) lo).indicator 1) g +
        clockInt α b ((Ioc lo hi).indicator 1) g) (normLGFLaw d) :=
      (aemeasurable_clockInt hd hb _ _).add (aemeasurable_clockInt hd hb _ _)
    rw [lintegral_add_left' hm12, lintegral_add_left' (aemeasurable_clockInt hd hb _ _)]
  -- the right side splits
  have hRint : ∫⁻ t in Ioi (0 : ℝ), (Ioc (0 : ℝ) N).indicator 1 t * ENNReal.ofReal (gmcWeight d α (b t.toNNReal)) =
      (∫⁻ t in Ioi (0 : ℝ), (Ioc (0 : ℝ) lo).indicator 1 t * ENNReal.ofReal (gmcWeight d α (b t.toNNReal))) +
      (∫⁻ t in Ioi (0 : ℝ), (Ioc lo hi).indicator 1 t * ENNReal.ofReal (gmcWeight d α (b t.toNNReal))) +
      (∫⁻ t in Ioi (0 : ℝ), (Ioc hi N).indicator 1 t * ENNReal.ofReal (gmcWeight d α (b t.toNNReal))) := by
    simp_rw [hsplit, add_mul]
    have hm12 : Measurable fun t : ℝ => (Ioc (0 : ℝ) lo).indicator (1 : ℝ → ℝ≥0∞) t *
        ENNReal.ofReal (gmcWeight d α (b t.toNNReal)) +
        (Ioc lo hi).indicator 1 t * ENNReal.ofReal (gmcWeight d α (b t.toNNReal)) :=
      ((measurable_indicator_one _ _).mul hw).add ((measurable_indicator_one _ _).mul hw)
    have hm1 : Measurable fun t : ℝ => (Ioc (0 : ℝ) lo).indicator (1 : ℝ → ℝ≥0∞) t *
        ENNReal.ofReal (gmcWeight d α (b t.toNNReal)) := (measurable_indicator_one _ _).mul hw
    rw [lintegral_add_left hm12, lintegral_add_left hm1]
  have htot := hb.firstMoment n
  have hfin : ∫⁻ t in Ioi (0 : ℝ), (Ioc (0 : ℝ) N).indicator 1 t * ENNReal.ofReal (gmcWeight d α (b t.toNNReal)) ≠ ⊤ :=
    lintegral_weight_path_ne_top b (continuous_ofReal_gmcWeight hd α) (fun _ => ENNReal.ofReal_ne_top)
      ENNReal.one_ne_top (indicator_one_le 0 N) (T := N)
      (fun t ht => indicator_of_notMem (fun h => absurd h.2 (not_le.2 ht)) _)
  rw [hLint, hRint] at htot
  rw [hRint] at hfin
  exact eq_of_le_of_add_add_eq (hb.lintegral_clockInt_Ioc_le hd hin hfm _ _) (hb.lintegral_clockInt_Ioc_le hd hin hfm _ _)
    (hb.lintegral_clockInt_Ioc_le hd hin hfm _ _) htot hfin

/-- `Ψ_f(y) = w_α(y) E f((g + αK(y,·), φ)_{φ∈J})` is continuous (GMCTilings' `continuous_lintegral_cylF`). -/
theorem continuous_rootDens_cylF (hd : 2 ≤ d) (α : ℝ) {J : Finset (TestRd d)} (f : (J → ℝ) →ᵇ ℝ≥0) :
    Continuous (rootDens α (GMCTilings.Rerooting.cylF f)) := by
  have h1 := continuous_ofReal_gmcWeight hd α
  have h2 := GMCTilings.Rerooting.continuous_lintegral_cylF hd α f
  rw [continuous_iff_continuousAt]
  intro y
  exact ENNReal.Tendsto.mul h1.continuousAt (Or.inr (GMCTilings.Rerooting.lintegral_cylF_ne_top hd f _))
    h2.continuousAt (Or.inr ENNReal.ofReal_ne_top)

/-- **The Campbell rectangles along a good path** (Props L1.13, L1.14):
`E[f((g,φ)_{φ∈J}) (F_g(hi) − F_g(lo))] = ∫_{lo}^{hi} w_α(b_t) E f((g + αK(b_t,·), φ)_{φ∈J}) dt`. -/
theorem IsGoodPath.lintegral_cylF_mul_clockInt (hd : 2 ≤ d) (hin : CanonIsGMCOfInput.{0} d α)
    (hfm : CanonFirstMoment d α) {b : BrownianPath d} (hb : IsGoodPath α b) {lo hi : ℝ} (hlo : 0 ≤ lo)
    (hlh : lo ≤ hi) {J : Finset (TestRd d)} (f : (J → ℝ) →ᵇ ℝ≥0) :
    ∫⁻ g, GMCTilings.Rerooting.cylF f g * clockInt α b ((Ioc lo hi).indicator 1) g ∂(normLGFLaw d) =
      ∫⁻ t in Ioi (0 : ℝ), (Ioc lo hi).indicator 1 t * rootDens α (GMCTilings.Rerooting.cylF f) (b t.toNNReal) :=
  lintegral_mul_clockInt_eq hd hin hfm b (measurable_indicator_one lo hi) ENNReal.one_ne_top (indicator_one_le lo hi)
    (T := hi) (fun t ht => indicator_of_notMem (fun h => absurd h.2 (not_le.2 ht)) _)
    (hb.clockExists.mono fun g hg => tendsto_approxInt_Ioc hd hg lo hi) (hb.lintegral_clockInt_Ioc hd hin hfm hlo hlh)
    (GMCTilings.Rerooting.measurable_cylF f) (M := ((nndist f 0 : ℝ≥0) : ℝ≥0∞)) ENNReal.coe_ne_top
    (fun g => ENNReal.coe_le_coe.2 (BoundedContinuousFunction.NNReal.upper_bound f _)) (continuous_rootDens_cylF hd α f)

end LBMHigherDim
