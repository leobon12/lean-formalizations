import AlmostSureLFPP.LimDet
import AlmostSureLFPP.NerNear
import AlmostSureLFPP.DirWeyl
import AlmostSureLFPP.SlfMain
import NonposCharge.Proofs.S15Sca

/-!
# Step B6n, the probabilistic part

* `lim_one`: one realization and one weight.
* `tendsto_ac`, `exists_diag`: absolutely continuous measures; one subsequence along which countably many sequences of events with probability `→ 0` stop.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory TopologicalSpace Set Filter Topology PositiveQMetric NonposCharge AlmostSureLFPP.Skel
open HigherDimLQGMetric (IsNormalizedLGF addFun)
open scoped ENNReal

namespace AlmostSureLFPP.Lim
variable {d : ℕ}

/-! ### One realization -/

/-- **One weight `f`**: `D'` is `e^{-ψc}e^{ψf}·D`, the metric of the shifted world, and `φ_n + (g_n - c)` its cutoff fields. -/
theorem lim_one {ψ c C₀ : ℝ} (hψ : 0 < ψ) (hC₀ : 1 ≤ C₀) {f : C(Space d, ℝ)} {M D' : LSCMetric (Space d)} (hM : ∀ p, expWeight ψ f M p = ENNReal.ofReal (Real.exp (ψ * c)) * D' p)
    (hl : D'.toExtMetric.IsLength) (hc : EucCont D'.toExtMetric) (hS : SInf D'.toExtMetric) {φ g : ℕ → C(Space d, ℝ)} (hg : ∀ η : ℝ, 0 < η → ∀ᶠ n in atTop, ∀ x, |g n x - f x| ≤ η) {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0))
    (H : ∀ R K : ℕ, 1 ≤ R → 1 ≤ K → ∀ᶠ n in atTop, AllPart D'.toExtMetric (pathMet ψ (φ n + (g n - ContinuousMap.const _ c))) R K C₀ (δ n) ∧ AllPart (pathMet ψ (φ n + (g n - ContinuousMap.const _ c))) D'.toExtMetric R K C₀ (δ n))
    {E : LSC d} (hE : Tendsto (fun n => pLSC ψ (φ n + f)) atTop (𝓝 E)) (p : Space d × Space d) :
    ENNReal.ofReal C₀⁻¹ * expWeight ψ f M p ≤ E p ∧ E p ≤ ENNReal.ofReal C₀ * expWeight ψ f M p := by
  set K : ℝ≥0∞ := ENNReal.ofReal (Real.exp (ψ * c)) with hK
  set K' : ℝ≥0∞ := ENNReal.ofReal (Real.exp (ψ * -c)) with hK'
  have hKK : K * K' = 1 := by rw [hK, hK', ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, mul_neg, add_neg_cancel, Real.exp_zero, ENNReal.ofReal_one]
  -- the cutoffs of the shifted world converge to `e^{-ψc} E`
  have h1 := Dir.near_shift (l := atTop) (c := -c) hψ (fun n => φ n + (g n - f)) (f - ContinuousMap.const _ c) (fun n => f + (f - g n) - ContinuousMap.const _ c) fun η hη => (hg η hη).mono fun n hn x => by
    change |f x + (f x - g n x) - c - (f x - c)| ≤ η
    rw [show f x + (f x - g n x) - c - (f x - c) = -(g n x - f x) by ring, abs_neg]; exact hn x
  have e1 : ∀ n, φ n + (g n - f) + (f - ContinuousMap.const _ c) = φ n + (g n - ContinuousMap.const _ c) := fun n => by abel
  have e2 : ∀ n, φ n + (g n - f) + (f + (f - g n) - ContinuousMap.const _ c - ContinuousMap.const _ (-c)) = φ n + f := fun n => by
    ext x; change φ n x + (g n x - f x) + (f x + (f x - g n x) - c - -c) = φ n x + f x; ring
  simp only [e1, e2] at h1
  have hE' : Assembly.EpiConverges (fun n p => lfppDist ψ (φ n + f) p) E := by
    have := (lsc_tendsto_iff _ _).1 hE
    simp only [pLSC_apply] at this
    exact this
  have h2 := Dir.epi_perturb ENNReal.ofReal_ne_top h1 hE'
  let E' : LSC d := ⟨fun p => K' * E p, lsc_of_epi h2⟩
  have hE'' : Tendsto (fun n => pLSC ψ (φ n + (g n - ContinuousMap.const _ c))) atTop (𝓝 E') := by
    refine (lsc_tendsto_iff _ _).2 ?_
    simp only [pLSC_apply]
    exact h2
  have hu : K' * E p ≤ ENNReal.ofReal C₀ * D' p := upper hC₀ hl hc hE'' hδ (fun R M hR hM => (H R M hR hM).mono fun n h => h.1) p.1 p.2
  have hlo : D' p ≤ ENNReal.ofReal C₀ * (K' * E p) := lower hC₀ hc hS hE'' hδ (fun R M hR hM => (H R M hR hM).mono fun n h => h.2) p.1 p.2
  have hC : ENNReal.ofReal C₀⁻¹ * ENNReal.ofReal C₀ = 1 := by rw [← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ (by positivity), ENNReal.ofReal_one]
  rw [hM p]
  constructor
  · calc ENNReal.ofReal C₀⁻¹ * (K * D' p) ≤ ENNReal.ofReal C₀⁻¹ * (K * (ENNReal.ofReal C₀ * (K' * E p))) := by gcongr
      _ = (ENNReal.ofReal C₀⁻¹ * ENNReal.ofReal C₀) * (K * K') * E p := by ring
      _ = E p := by rw [hC, hKK, one_mul, one_mul]
  · calc E p = K * (K' * E p) := by rw [← mul_assoc, hKK, one_mul]
      _ ≤ K * (ENNReal.ofReal C₀ * D' p) := by gcongr
      _ = _ := by ring

/-! ### Measures -/

theorem tendsto_ac {Ω : Type*} [MeasurableSpace Ω] {P P' : Measure Ω} [IsFiniteMeasure P] [IsFiniteMeasure P'] (h : P ≪ P') {S : ℕ → Set Ω} (hS : Tendsto (fun n => P' (S n)) atTop (𝓝 0)) : Tendsto (fun n => P (S n)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n => ∫⁻ x in toMeasurable P' (S n), P.rnDeriv P' x ∂P') atTop (𝓝 0) :=
    tendsto_setLIntegral_zero (Measure.lintegral_rnDeriv_lt_top P P').ne (by simpa only [Function.comp_def, measure_toMeasurable] using hS)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => bot_le) fun n => ?_
  rw [Measure.setLIntegral_rnDeriv h]
  exact measure_mono (subset_toMeasurable _ _)

/-- countably many sequences of events with probability `→ 0`: along one subsequence almost surely each of them stops -/
theorem exists_diag {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {S : ℕ → ℕ → Set Ω} (hS : ∀ e, Tendsto (fun n => P (S e n)) atTop (𝓝 0)) {u : ℕ → ℕ} (hu : Tendsto u atTop atTop) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ ∀ᵐ ω ∂P, ∀ e, ∀ᶠ k in atTop, ω ∉ S e (u (s k)) := by
  have h1 : ∀ k : ℕ, ∀ᶠ n in atTop, ∀ e ∈ Finset.range k, P (S e (u n)) ≤ (2⁻¹ : ℝ≥0∞) ^ k := fun k => (Finset.eventually_all _).2 fun e _ =>
    (((hS e).comp hu).eventually (gt_mem_nhds (ENNReal.pow_pos (by simp) k))).mono fun n hn => le_of_lt hn
  obtain ⟨s, hs, h2⟩ := extraction_forall_of_eventually h1
  refine ⟨s, hs, ae_all_iff.2 fun e => ?_⟩
  have h3 : ∑' k, P (S e (u (s (k + (e + 1))))) ≠ ∞ := by
    refine ne_top_of_le_ne_top (b := ∑' k : ℕ, (2⁻¹ : ℝ≥0∞) ^ k) (by rw [ENNReal.tsum_geometric]; simp) (ENNReal.tsum_le_tsum fun k => ?_)
    exact (h2 (k + (e + 1)) e (Finset.mem_range.2 (by omega))).trans (pow_le_pow_of_le_one bot_le (by simp) (by omega))
  filter_upwards [ae_eventually_notMem h3] with ω hω
  obtain ⟨N, hN⟩ := eventually_atTop.1 hω
  refine eventually_atTop.2 ⟨N + (e + 1), fun k hk => ?_⟩
  have := hN (k - (e + 1)) (by omega)
  rwa [Nat.sub_add_cancel (by omega)] at this

end AlmostSureLFPP.Lim
