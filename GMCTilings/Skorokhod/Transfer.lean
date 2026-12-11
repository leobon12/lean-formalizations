import GMCTilings.Skorokhod.Discretize
import ParameterizedWalk.Path.PathSpaceLaws

/-!
# The transfer lemma for clause (d) of Theorem 1.1 (ruling G12)

* `levyProkhorovEDist_map_le_of_lipschitz`: a measurable `1`-Lipschitz map does not increase the Lévy–Prokhorov distance;
* `levyProkhorovEDist_cadlag_le`: for a coupling of a continuous path `X` and a càdlàg path `S`, the `J1` Prokhorov distance from the law of `S` to `ι_# ν`
  is at most `a + d^Pr(law X, ν)`, as soon as `Q[d_lu(S, X) > a] ≤ a`;
* `transfer_kernel`: the conditional form, in probability over the conditioning variable;
* `levyProkhorovEDist_bind_le`, `tendstoInProb_bind`: the mixture inequality (ARCHITECTURE Details D6) and its form in probability;
* `TendstoInProb.of_tendsto_lintegral`: the conditional Markov inequality, from the joint law to the conditional laws.

There is no `d_BL`: all statements are in the Lévy–Prokhorov distance of Theorem 1.1.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace GMCTilings

open BouRabeeGwynne ParameterizedWalk CadlagPath

variable {d : ℕ}

/-! ### Convergence in probability -/

/-- `D i → 0` in `P`-probability along `F`; the events are measured as outer measures. For `F = 𝓝[>] 0` this is `TendstoZeroInProb` of the frozen statement. -/
def TendstoInProb {ι Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (F : Filter ι) (D : ι → Ω → ℝ≥0∞) : Prop :=
  ∀ η : ℝ, 0 < η → Tendsto (fun i => P {ω | ENNReal.ofReal η ≤ D i ω}) F (𝓝 0)

namespace TendstoInProb

variable {ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {F : Filter ι} {D D₁ D₂ : ι → Ω → ℝ≥0∞}

/-- Domination by a sum of two terms that tend to `0` in probability. -/
theorem of_le_add (h₁ : TendstoInProb P F D₁) (h₂ : TendstoInProb P F D₂)
    (hle : ∀ᶠ i in F, ∀ᵐ ω ∂P, D i ω ≤ D₁ i ω + D₂ i ω) : TendstoInProb P F D := by
  intro η hη
  have hη2 := half_pos hη
  have hsum := (h₁ (η / 2) hη2).add (h₂ (η / 2) hη2)
  rw [add_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [hle] with i hi
  refine (measure_mono_ae ?_).trans (measure_union_le _ _)
  filter_upwards [hi] with ω hω hmem
  by_contra hcon
  simp only [mem_union, mem_ofPred_eq, not_or, not_le] at hcon
  have h3 : ENNReal.ofReal η = ENNReal.ofReal (η / 2) + ENNReal.ofReal (η / 2) := by
    rw [← ENNReal.ofReal_add hη2.le hη2.le, add_halves]
  have hmem' : ENNReal.ofReal η ≤ D i ω := hmem
  exact absurd (hmem'.trans hω) (not_le.2 (h3 ▸ ENNReal.add_lt_add hcon.1 hcon.2))

/-- Domination. -/
theorem of_le (h₁ : TendstoInProb P F D₁) (hle : ∀ᶠ i in F, ∀ᵐ ω ∂P, D i ω ≤ D₁ i ω) : TendstoInProb P F D := by
  intro η hη
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (h₁ η hη) (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [hle] with i hi
  refine measure_mono_ae ?_
  filter_upwards [hi] with ω hω hmem
  exact le_trans (α := ℝ≥0∞) hmem hω

/-- The conditional Markov inequality: if the expected conditional probabilities tend to `0`, then the conditional probabilities tend to `0` in probability. -/
theorem of_tendsto_lintegral (hmeas : ∀ᶠ i in F, AEMeasurable (D i) P)
    (h : Tendsto (fun i => ∫⁻ ω, D i ω ∂P) F (𝓝 0)) : TendstoInProb P F D := by
  intro η hη
  have hηpos : ENNReal.ofReal η ≠ 0 := (ENNReal.ofReal_pos.2 hη).ne'
  have hlim : Tendsto (fun i => (ENNReal.ofReal η)⁻¹ * ∫⁻ ω, D i ω ∂P) F (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul h (Or.inr (ENNReal.inv_ne_top.2 hηpos))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [hmeas] with i hi
  have hm := mul_meas_ge_le_lintegral₀ hi (ENNReal.ofReal η)
  calc P {ω | ENNReal.ofReal η ≤ D i ω}
      = (ENNReal.ofReal η)⁻¹ * (ENNReal.ofReal η * P {ω | ENNReal.ofReal η ≤ D i ω}) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hηpos ENNReal.ofReal_ne_top, one_mul]
    _ ≤ (ENNReal.ofReal η)⁻¹ * ∫⁻ ω, D i ω ∂P := mul_le_mul_right hm _

end TendstoInProb

/-! ### Lipschitz images and couplings -/

section General

variable {E E' : Type*} [PseudoEMetricSpace E] [MeasurableSpace E] [PseudoEMetricSpace E'] [MeasurableSpace E']
  [OpensMeasurableSpace E']

/-- **A measurable `1`-Lipschitz map does not increase the Lévy–Prokhorov distance.** -/
theorem levyProkhorovEDist_map_le_of_lipschitz {f : E → E'} (hf : Measurable f) (hL : ∀ a b, edist (f a) (f b) ≤ edist a b)
    (μ ν : Measure E) : levyProkhorovEDist (μ.map f) (ν.map f) ≤ levyProkhorovEDist μ ν := by
  have hsub : ∀ (c : ℝ≥0∞), c < ∞ → ∀ B : Set E', Metric.thickening c.toReal (f ⁻¹' B) ⊆ f ⁻¹' Metric.thickening c.toReal B := by
    intro c hc B a ha
    rw [Metric.mem_thickening_iff_infEDist_lt, ENNReal.ofReal_toReal hc.ne] at ha
    obtain ⟨b, hb, hab⟩ := Metric.infEDist_lt_iff.1 ha
    change f a ∈ Metric.thickening c.toReal B
    rw [Metric.mem_thickening_iff_infEDist_lt, ENNReal.ofReal_toReal hc.ne]
    exact (Metric.infEDist_le_edist_of_mem (x := f a) (show f b ∈ B from hb)).trans_lt ((hL a b).trans_lt hab)
  refine levyProkhorovEDist_le_of_forall _ _ _ fun ε B hδε hε hB => ⟨?_, ?_⟩
  · rw [Measure.map_apply hf hB, Measure.map_apply hf Metric.isOpen_thickening.measurableSet]
    refine (left_measure_le_of_levyProkhorovEDist_lt hδε (hf hB)).trans (add_le_add (measure_mono (hsub ε hε B)) le_rfl)
  · rw [Measure.map_apply hf hB, Measure.map_apply hf Metric.isOpen_thickening.measurableSet]
    refine (right_measure_le_of_levyProkhorovEDist_lt hδε (hf hB)).trans (add_le_add (measure_mono (hsub ε hε B)) le_rfl)

end General

/-- The inclusion `ι` of `C([0,∞), ℝ^d)` does not increase the Prokhorov distance. -/
theorem levyProkhorovEDist_map_toCadlag_le (μ ν : Measure (PathSpace d)) :
    levyProkhorovEDist (μ.map toCadlag) (ν.map toCadlag) ≤ levyProkhorovEDist μ ν :=
  levyProkhorovEDist_map_le_of_lipschitz measurable_toCadlag edist_toCadlag_le μ ν

/-- **The transfer inequality.** Let `X` be a continuous and `S` a càdlàg path on one probability space. If `Q[d_lu(S, X) > a] ≤ a`, then the `J1` Prokhorov distance
from the law of `S` to `ι_# ν` is at most `a + d^Pr(law X, ν)`. The event need not be measurable. -/
theorem levyProkhorovEDist_cadlag_le {Z : Type*} [MeasurableSpace Z] {Q : Measure Z} {X : Z → PathSpace d} {S : Z → CadlagPath d}
    (hX : AEMeasurable X Q) (hS : AEMeasurable S Q) (ν : Measure (PathSpace d)) {a : ℝ≥0∞}
    (ha : Q {z | a < luDist (S z) (toCadlag (X z))} ≤ a) :
    levyProkhorovEDist (Q.map S) (ν.map toCadlag) ≤ a + levyProkhorovEDist (Q.map X) ν := by
  have hmap : (Q.map X).map toCadlag = Q.map (fun z => toCadlag (X z)) :=
    AEMeasurable.map_map_of_aemeasurable measurable_toCadlag.aemeasurable hX
  have h1 : levyProkhorovEDist (Q.map S) ((Q.map X).map toCadlag) ≤ a := by
    rw [hmap]
    refine levyProkhorovEDist_map_le_of_coupling hS (measurable_toCadlag.comp_aemeasurable hX)
      ((measure_mono fun z hz => ?_).trans ha)
    exact lt_of_lt_of_le hz (edist_le_luDist _ _)
  exact (levyProkhorovEDist_triangle _ _ _).trans (add_le_add h1 (levyProkhorovEDist_map_toCadlag_le _ _))

/-- **The transfer lemma, in conditional form.** For each index `i` and each value `ω` of the conditioning variable (the field, or the field and the point process), `Q i ω`
is the conditional law of the underlying randomness (the walk trajectory), carrying a continuous path `X i ω` and a càdlàg path `S i ω`. If the conditional laws of `X` converge to
`L i ω` for `d^Pr`, in `P`-probability, and `d_lu(S, X) → 0` in conditional probability, in `P`-probability, then the conditional laws of `S` converge to `ι_# L i ω` for `d^Pr` of the
`J1` metric, in `P`-probability. -/
theorem transfer_kernel {ι Ω Z : Type*} [MeasurableSpace Ω] [MeasurableSpace Z] {P : Measure Ω} {F : Filter ι}
    (Q : ι → Ω → Measure Z) (X : ι → Ω → Z → PathSpace d) (S : ι → Ω → Z → CadlagPath d) (L : ι → Ω → Measure (PathSpace d))
    (hX : ∀ᶠ i in F, ∀ᵐ ω ∂P, AEMeasurable (X i ω) (Q i ω)) (hS : ∀ᶠ i in F, ∀ᵐ ω ∂P, AEMeasurable (S i ω) (Q i ω))
    (hlaw : TendstoInProb P F fun i ω => levyProkhorovEDist ((Q i ω).map (X i ω)) (L i ω))
    (hlu : ∀ a : ℝ, 0 < a → TendstoInProb P F fun i ω => Q i ω {z | ENNReal.ofReal a ≤ luDist (S i ω z) (toCadlag (X i ω z))}) :
    TendstoInProb P F fun i ω => levyProkhorovEDist ((Q i ω).map (S i ω)) ((L i ω).map toCadlag) := by
  intro η hη
  have hη2 := half_pos hη
  have hsum := (hlu (η / 2) hη2 (η / 2) hη2).add (hlaw (η / 2) hη2)
  rw [add_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [hX, hS] with i hXi hSi
  refine (measure_mono_ae ?_).trans (measure_union_le _ _)
  filter_upwards [hXi, hSi] with ω hXω hSω hmem
  by_contra hcon
  simp only [mem_union, mem_ofPred_eq, not_or, not_le] at hcon
  have hsub : {z | ENNReal.ofReal (η / 2) < luDist (S i ω z) (toCadlag (X i ω z))} ⊆
      {z | ENNReal.ofReal (η / 2) ≤ luDist (S i ω z) (toCadlag (X i ω z))} := fun z hz => le_of_lt (α := ℝ≥0∞) hz
  have h1 := levyProkhorovEDist_cadlag_le hXω hSω (L i ω) (a := ENNReal.ofReal (η / 2))
    ((measure_mono hsub).trans hcon.1.le)
  have h3 : ENNReal.ofReal η = ENNReal.ofReal (η / 2) + ENNReal.ofReal (η / 2) := by
    rw [← ENNReal.ofReal_add hη2.le hη2.le, add_halves]
  have hmem' : ENNReal.ofReal η ≤ levyProkhorovEDist ((Q i ω).map (S i ω)) ((L i ω).map toCadlag) := hmem
  exact absurd (hmem'.trans h1) (not_le.2 (h3 ▸ ENNReal.add_lt_add_left (by simp) hcon.2))

/-! ### Mixtures -/

section Mixture

variable {B E : Type*} [MeasurableSpace B] [PseudoEMetricSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]

/-- **The mixture inequality** (ARCHITECTURE Details D6). If `Q[d^Pr(K_s, ν) ≥ η] ≤ q`, then `d^Pr(∫ K_s dR, ν) ≤ η + q`. The event need not be measurable. -/
theorem levyProkhorovEDist_bind_le {Q : Measure B} [IsProbabilityMeasure Q] {K : B → Measure E} (hK : AEMeasurable K Q)
    (hK1 : ∀ᵐ s ∂Q, K s univ ≤ 1) {ν : Measure E} (hν : ν univ ≤ 1) {η q : ℝ≥0∞}
    (hq : Q {s | η ≤ levyProkhorovEDist (K s) ν} ≤ q) :
    levyProkhorovEDist (Q.bind K) ν ≤ η + q := by
  refine levyProkhorovEDist_le_of_forall _ _ _ fun ε A hε hεtop hA => ?_
  have hηε : η < ε := le_self_add.trans_lt hε
  set T := toMeasurable Q {s | η ≤ levyProkhorovEDist (K s) ν} with hT
  have hTm : MeasurableSet T := measurableSet_toMeasurable _ _
  have hRT : Q T ≤ q := by rw [hT, measure_toMeasurable]; exact hq
  have hgood : ∀ s, s ∉ T → levyProkhorovEDist (K s) ν < η := fun s hs =>
    not_le.1 fun h => hs (subset_toMeasurable _ _ h)
  have hthick : ∀ κ : Measure E, κ (Metric.thickening η.toReal A) ≤ κ (Metric.thickening ε.toReal A) := fun κ =>
    measure_mono (Metric.thickening_mono (ENNReal.toReal_mono hεtop.ne hηε.le) A)
  have hthickm : MeasurableSet (Metric.thickening η.toReal A) := Metric.isOpen_thickening.measurableSet
  have hind : ∫⁻ s, T.indicator (1 : B → ℝ≥0∞) s ∂Q = Q T := lintegral_indicator_one hTm
  have hindm : Measurable (T.indicator (1 : B → ℝ≥0∞)) := measurable_one.indicator hTm
  constructor
  · rw [Measure.bind_apply hA hK]
    calc ∫⁻ s, K s A ∂Q ≤ ∫⁻ s, (ν (Metric.thickening η.toReal A) + η) + T.indicator (1 : B → ℝ≥0∞) s ∂Q := by
          refine lintegral_mono_ae ?_
          filter_upwards [hK1] with s hs
          by_cases hsT : s ∈ T
          · rw [indicator_of_mem hsT]
            exact (measure_mono (subset_univ _)).trans (hs.trans le_add_self)
          · exact (left_measure_le_of_levyProkhorovEDist_lt (hgood s hsT) hA).trans le_self_add
      _ = (ν (Metric.thickening η.toReal A) + η) + Q T := by
          rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one, hind]
      _ ≤ ν (Metric.thickening ε.toReal A) + ε := by
          rw [add_assoc]
          exact add_le_add (hthick ν) ((add_le_add le_rfl hRT).trans hε.le)
  · calc ν A = ∫⁻ _, ν A ∂Q := by rw [lintegral_const, measure_univ, mul_one]
      _ ≤ ∫⁻ s, K s (Metric.thickening η.toReal A) + (η + T.indicator (1 : B → ℝ≥0∞) s) ∂Q := by
          refine lintegral_mono fun s => ?_
          by_cases hsT : s ∈ T
          · rw [indicator_of_mem hsT]
            exact (measure_mono (subset_univ _)).trans (hν.trans (le_trans le_add_self le_add_self))
          · rw [← add_assoc]
            exact (right_measure_le_of_levyProkhorovEDist_lt (hgood s hsT) hA).trans le_self_add
      _ = (Q.bind K) (Metric.thickening η.toReal A) + (η + Q T) := by
          have hg : Measurable fun s => η + T.indicator (1 : B → ℝ≥0∞) s := measurable_const.add hindm
          rw [lintegral_add_right _ hg, Measure.bind_apply hthickm hK,
            lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one, hind]
      _ ≤ (Q.bind K) (Metric.thickening ε.toReal A) + ε :=
          add_le_add (hthick _) ((add_le_add le_rfl hRT).trans hε.le)

/-- **The mixture inequality in probability**: from the quenched kernels to their mixtures, against a limit `ν i ω` that does not depend on the mixing variable. -/
theorem tendstoInProb_bind {ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {F : Filter ι}
    (Q : ι → Ω → Measure B) (K : ι → Ω → B → Measure E) (ν : ι → Ω → Measure E)
    (hgood : ∀ᶠ i in F, ∀ᵐ ω ∂P, IsProbabilityMeasure (Q i ω) ∧ AEMeasurable (K i ω) (Q i ω) ∧
      (∀ᵐ s ∂Q i ω, K i ω s univ ≤ 1) ∧ ν i ω univ ≤ 1)
    (hq : ∀ a : ℝ, 0 < a → TendstoInProb P F fun i ω => Q i ω {s | ENNReal.ofReal a ≤ levyProkhorovEDist (K i ω s) (ν i ω)}) :
    TendstoInProb P F fun i ω => levyProkhorovEDist ((Q i ω).bind (K i ω)) (ν i ω) := by
  intro η hη
  have hη2 := half_pos hη
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hq (η / 2) hη2 (η / 2) hη2)
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [hgood] with i hi
  refine measure_mono_ae ?_
  filter_upwards [hi] with ω hω hmem
  obtain ⟨h1, h2, h3, h4⟩ := hω
  by_contra hcon
  have hcon' := not_le.1 hcon
  have h5 := levyProkhorovEDist_bind_le h2 h3 h4 (η := ENNReal.ofReal (η / 2)) le_rfl
  have h6 : ENNReal.ofReal η = ENNReal.ofReal (η / 2) + ENNReal.ofReal (η / 2) := by
    rw [← ENNReal.ofReal_add hη2.le hη2.le, add_halves]
  have hmem' : ENNReal.ofReal η ≤ levyProkhorovEDist ((Q i ω).bind (K i ω)) (ν i ω) := hmem
  exact absurd (hmem'.trans h5) (not_le.2 (h6 ▸ ENNReal.add_lt_add_left (by simp) hcon'))

omit [PseudoEMetricSpace E] [OpensMeasurableSpace E] in
/-- The image of a mixture is the mixture of the images. -/
lemma map_bind_eq {E' : Type*} [MeasurableSpace E'] {Q : Measure B} {K : B → Measure E} (hK : AEMeasurable K Q) {g : E → E'}
    (hg : Measurable g) : (Q.bind K).map g = Q.bind fun s => (K s).map g := by
  have hK' : AEMeasurable (fun s => (K s).map g) Q := (Measure.measurable_map g hg).comp_aemeasurable hK
  ext A hA
  rw [Measure.map_apply hg hA, Measure.bind_apply (hg hA) hK, Measure.bind_apply hA hK']
  exact lintegral_congr fun s => (Measure.map_apply hg hA).symm

end Mixture

/-! ### The walk: step path versus interpolation -/

/-- The step path is within the length of the current step of the interpolation. -/
lemma dist_stepFun_polyLine (t₀ : ℝ≥0) (x : ℕ → Euc d) (t : ℝ≥0) :
    dist (stepFun t₀ x t) (polyLine x (t / t₀)) ≤ dist (x (⌊t / t₀⌋₊ + 1)) (x ⌊t / t₀⌋₊) := by
  set u := t / t₀ with hu
  have h0 : 0 ≤ (u : ℝ) - ⌊u⌋₊ := by
    have : ((⌊u⌋₊ : ℝ≥0) : ℝ) ≤ u := by exact_mod_cast Nat.floor_le (zero_le : (0 : ℝ≥0) ≤ u)
    simpa using this
  have h1 : (u : ℝ) - ⌊u⌋₊ ≤ 1 := by
    have : (u : ℝ) < ((⌊u⌋₊ : ℝ≥0) : ℝ) + 1 := by exact_mod_cast Nat.lt_floor_add_one u
    have h2 : (u : ℝ) < (⌊u⌋₊ : ℝ) + 1 := by simpa using this
    linarith
  simp only [stepFun, polyLine, ← hu, dist_eq_norm]
  rw [show x ⌊u⌋₊ - (x ⌊u⌋₊ + ((u : ℝ) - ⌊u⌋₊) • (x (⌊u⌋₊ + 1) - x ⌊u⌋₊)) =
    -(((u : ℝ) - ⌊u⌋₊) • (x (⌊u⌋₊ + 1) - x ⌊u⌋₊)) by abel, norm_neg, norm_smul, Real.norm_of_nonneg h0]
  exact mul_le_of_le_one_left (norm_nonneg _) h1

/-- If the steps of the walk before time `N` have length at most `δ`, then `d_lu(step path, interpolation) ≤ δ + 2^{-N}`. -/
theorem luDist_stepPath_interpPath_le {t₀ : ℝ≥0} (ht₀ : 0 < t₀) (x : ℕ → Euc d) {N : ℕ} {δ : ℝ≥0∞}
    (h : ∀ j : ℕ, (j : ℝ≥0) * t₀ ≤ N → edist (x (j + 1)) (x j) ≤ δ) :
    luDist (stepPath t₀ x) (toCadlag (interpPath t₀ x)) ≤ δ + 2⁻¹ ^ N := by
  refine luDist_le_of_forall_le fun t ht => ?_
  have hj : (⌊t / t₀⌋₊ : ℝ≥0) * t₀ ≤ N := by
    refine le_trans ?_ ht
    rw [← le_div_iff₀ ht₀]
    exact Nat.floor_le zero_le
  refine le_trans ?_ (h _ hj)
  rw [edist_dist, edist_dist]
  refine ENNReal.ofReal_le_ofReal ?_
  have : stepPath t₀ x t = stepFun t₀ x t := by simp [stepPath, ht₀]
  rw [this]
  exact dist_stepFun_polyLine t₀ x t

/-- The interpolation is a measurable function of the trajectory. -/
theorem measurable_interpPath (t₀ : ℝ≥0) : Measurable (interpPath t₀ : (ℕ → Euc d) → PathSpace d) := by
  refine PathSpace.measurable_iff_eval.2 fun t => ?_
  change Measurable fun x : ℕ → Euc d => polyLine x (t / t₀)
  simp only [polyLine]
  have h : Measurable fun x : ℕ → Euc d => x (⌊t / t₀⌋₊ + 1) - x ⌊t / t₀⌋₊ :=
    (measurable_pi_apply _).sub (measurable_pi_apply _)
  have h2 : Measurable fun x : ℕ → Euc d =>
      (((t / t₀ : ℝ≥0) : ℝ) - ⌊t / t₀⌋₊) • (x (⌊t / t₀⌋₊ + 1) - x ⌊t / t₀⌋₊) :=
    (measurable_const_smul (((t / t₀ : ℝ≥0) : ℝ) - ⌊t / t₀⌋₊)).comp h
  exact (measurable_pi_apply _).add h2

/-- **Clause (d), quenched form.** (1.4) and `d_lu(step path, interpolation) → 0` give the `J1` convergence of the conditional laws of the step paths given `(h, 𝒫^ε)`. -/
theorem tendstoInProb_stepWalkLaw {ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {F : Filter ι}
    (A : ι → Ω → Set (Euc d)) (t₀ : ι → ℝ≥0) (L : ι → Ω → Measure (PathSpace d))
    (hlaw : TendstoInProb P F fun i ω => PathSpace.prokhorovDist (interpWalkLaw (A i ω) (t₀ i)) (L i ω))
    (hlu : ∀ a : ℝ, 0 < a → TendstoInProb P F fun i ω =>
      walkTrajLaw (A i ω) {x | ENNReal.ofReal a ≤ luDist (stepPath (t₀ i) x) (toCadlag (interpPath (t₀ i) x))}) :
    TendstoInProb P F fun i ω => levyProkhorovEDist (stepWalkLaw (A i ω) (t₀ i)) ((L i ω).map toCadlag) :=
  transfer_kernel (fun i ω => walkTrajLaw (A i ω)) (fun i _ => interpPath (t₀ i)) (fun i _ => stepPath (t₀ i)) L
    (Eventually.of_forall fun i => ae_of_all _ fun _ => (measurable_interpPath (t₀ i)).aemeasurable)
    (Eventually.of_forall fun i => ae_of_all _ fun _ => (measurable_stepPath (t₀ i)).aemeasurable) hlaw hlu

/-- The law of the walk trajectory given the intensity: the mixture of `walkTrajLaw` over the Poisson process. -/
noncomputable def annealedTrajLaw (M : Measure (Euc d)) : Measure (ℕ → Euc d) :=
  (pppLaw M).bind fun N => walkTrajLaw (nuclei N)

/-- **Clause (d), annealed form.** (1.5) and `d_lu(step path, interpolation) → 0` in the conditional probability given `h` give the `J1` convergence of the conditional laws of the step paths
given `h`. The quenched walk laws are assumed to be a.e. measurable in the configuration, as T1's Lemma 1.S(a) states. -/
theorem tendstoInProb_annealedStepLaw {ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {F : Filter ι}
    (M : ι → Ω → Measure (Euc d)) (t₀ : ι → ℝ≥0) (L : ι → Ω → Measure (PathSpace d))
    (hmeas : ∀ᶠ i in F, ∀ᵐ ω ∂P, AEMeasurable (fun N => walkTrajLaw (nuclei N)) (pppLaw (M i ω)))
    (hlaw : TendstoInProb P F fun i ω => PathSpace.prokhorovDist (annealedWalkLaw (M i ω) (t₀ i)) (L i ω))
    (hlu : ∀ a : ℝ, 0 < a → TendstoInProb P F fun i ω =>
      annealedTrajLaw (M i ω) {x | ENNReal.ofReal a ≤ luDist (stepPath (t₀ i) x) (toCadlag (interpPath (t₀ i) x))}) :
    TendstoInProb P F fun i ω => levyProkhorovEDist (annealedStepLaw (M i ω) (t₀ i)) ((L i ω).map toCadlag) := by
  have hX : ∀ i ω, AEMeasurable (fun N => walkTrajLaw (nuclei N)) (pppLaw (M i ω)) →
      annealedWalkLaw (M i ω) (t₀ i) = (annealedTrajLaw (M i ω)).map (interpPath (t₀ i)) := fun i ω h =>
    (map_bind_eq h (measurable_interpPath (t₀ i))).symm
  have hS : ∀ i ω, AEMeasurable (fun N => walkTrajLaw (nuclei N)) (pppLaw (M i ω)) →
      annealedStepLaw (M i ω) (t₀ i) = (annealedTrajLaw (M i ω)).map (stepPath (t₀ i)) := fun i ω h =>
    (map_bind_eq h (measurable_stepPath (t₀ i))).symm
  have hlaw' : TendstoInProb P F fun i ω =>
      levyProkhorovEDist ((annealedTrajLaw (M i ω)).map (interpPath (t₀ i))) (L i ω) := by
    refine TendstoInProb.of_le hlaw ?_
    filter_upwards [hmeas] with i hi
    filter_upwards [hi] with ω hω
    rw [← hX i ω hω]
    exact le_rfl
  have hmain := transfer_kernel (fun i ω => annealedTrajLaw (M i ω)) (fun i _ => interpPath (t₀ i))
    (fun i _ => stepPath (t₀ i)) L
    (Eventually.of_forall fun i => ae_of_all _ fun _ => (measurable_interpPath (t₀ i)).aemeasurable)
    (Eventually.of_forall fun i => ae_of_all _ fun _ => (measurable_stepPath (t₀ i)).aemeasurable) hlaw' hlu
  refine TendstoInProb.of_le hmain ?_
  filter_upwards [hmeas] with i hi
  filter_upwards [hi] with ω hω
  rw [hS i ω hω]

end GMCTilings
