import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# SV-18.1: the sequential finite-prefix principle

Lemma 13.27, paper text lines 4055–4089. The coupling hypothesis is precisely
pointwise eventual membership on a measurable construction event; no measurable
choice of a certificate or of an event index is made. Probabilities are real,
and the uniform infimum is taken in `EReal`, including an empty family.

The proof uses the increasing union of diagonal eventual events, an equivalent
continuity-from-below form of the source's Fatou argument.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Topology

namespace PositiveQMetric

/-- The first `J + 1` working events, indexed from zero. -/
def eventPrefix {Y : Type*} (A : ℕ → Set Y) (J : ℕ) : Set Y :=
  ⋃ j ≤ J, A j

theorem measurableSet_eventPrefix {Y : Type*} [MeasurableSpace Y]
    {A : ℕ → Set Y} (hA : ∀ j, MeasurableSet (A j)) (J : ℕ) :
    MeasurableSet (eventPrefix A J) :=
  MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun _ => hA j

/-- Lemma 13.27 / SV-18.1, including empty families and all real thresholds.
The strictly increasing subsequence retains its original indices in both the
law identity and the diagonal probability bound. -/
theorem sequential_finite_prefix.{u} {Y : Type u} [MeasurableSpace Y]
    (F : Set (Measure Y)) (_hF : ∀ μ ∈ F, IsProbabilityMeasure μ)
    (A : ℕ → Set Y) (hA : ∀ j, MeasurableSet (A j)) (p : ℝ)
    (hseq : ∀ (μ : ℕ → Measure Y), (∀ n, μ n ∈ F) →
      ∃ (σ : ℕ → ℕ), StrictMono σ ∧
        ∃ (Ω : Type u) (mΩ : MeasurableSpace Ω),
          letI := mΩ
          ∃ (P : Measure Ω), IsProbabilityMeasure P ∧
            ∃ (X : ℕ → Ω → Y), (∀ k, Measurable (X k)) ∧
              (∀ k, Measure.map (X k) P = μ (σ k)) ∧
              ∃ G : Set Ω, MeasurableSet G ∧ p < P.real G ∧
                ∀ ω ∈ G, ∃ j K : ℕ, ∀ k ≥ K, X k ω ∈ A j) :
    ∃ J, (p : EReal) < ⨅ μ : F, ((μ.val.real (eventPrefix A J) : ℝ) : EReal) := by
  classical
  by_cases hp : p < 0
  · refine ⟨0, lt_of_lt_of_le (show (p : EReal) < (0 : EReal) by exact_mod_cast hp) ?_⟩
    exact le_iInf fun μ => by exact_mod_cast measureReal_nonneg
  have hp0 : 0 ≤ p := le_of_not_gt hp
  by_contra hnot
  push Not at hnot
  have hchoice (n : ℕ) : ∃ μ : F,
      μ.val.real (eventPrefix A n) < p + 1 / ((n : ℝ) + 1) := by
    have he : (p : EReal) < ((p + 1 / ((n : ℝ) + 1) : ℝ) : EReal) := by
      exact_mod_cast (lt_add_of_pos_right p (by positivity : 0 < 1 / ((n : ℝ) + 1)))
    obtain ⟨μ, hμ⟩ := iInf_lt_iff.mp ((hnot n).trans_lt he)
    exact ⟨μ, EReal.coe_lt_coe_iff.mp hμ⟩
  choose μ hμ using hchoice
  obtain ⟨σ, hσ, Ω, mΩ, P, hP, X, hX, hlaw, G, _hG, hpG, hG⟩ :=
    hseq (fun n => (μ n).val) (fun n => (μ n).property)
  let : MeasurableSpace Ω := mΩ
  let : IsProbabilityMeasure P := hP
  let H : ℕ → Set Ω := fun n => ⋂ k ≥ n, X k ⁻¹' eventPrefix A (σ k)
  have hHm : Monotone H := by
    intro n m hnm ω hω
    simp only [H, mem_iInter] at hω ⊢
    intro k hmk
    exact hω k (hnm.trans hmk)
  have hHbound (n : ℕ) : P.real (H n) ≤ p := by
    have hlim : Tendsto (fun k : ℕ => p + 1 / ((σ k : ℝ) + 1)) atTop (𝓝 p) := by
      simpa only [add_zero, Function.comp_apply] using
        (tendsto_const_nhds (x := p)).add
          (tendsto_one_div_add_atTop_nhds_zero_nat.comp hσ.tendsto_atTop)
    apply ge_of_tendsto hlim
    filter_upwards [eventually_ge_atTop n] with k hk
    have hsub : H n ⊆ X k ⁻¹' eventPrefix A (σ k) := by
      intro ω hω
      exact mem_iInter.mp (mem_iInter.mp hω k) hk
    have hle := measureReal_mono (μ := P) hsub
    have heq : P.real (X k ⁻¹' eventPrefix A (σ k)) =
        (μ (σ k)).val.real (eventPrefix A (σ k)) := by
      rw [← hlaw k, map_measureReal_apply (hX k) (measurableSet_eventPrefix hA _)]
    exact hle.trans (heq ▸ (hμ (σ k)).le)
  have hGsub : G ⊆ ⋃ n, H n := by
    intro ω hω
    obtain ⟨j, K, hK⟩ := hG ω hω
    refine mem_iUnion.mpr ⟨max j K, ?_⟩
    simp only [H, mem_iInter, mem_preimage, eventPrefix, mem_iUnion]
    intro k hk
    exact ⟨j, (le_max_left j K).trans (hk.trans (hσ.id_le k)),
      hK k ((le_max_right j K).trans hk)⟩
  have hHenn (n : ℕ) : P (H n) ≤ ENNReal.ofReal p := by
    rw [← ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal (hHbound n)
  have hunion : P (⋃ n, H n) ≤ ENNReal.ofReal p := by
    rw [hHm.measure_iUnion]
    exact iSup_le hHenn
  have hGP : P.real G ≤ p := by
    have he := (measure_mono hGsub).trans hunion
    have ht := ENNReal.toReal_mono ENNReal.ofReal_ne_top he
    simpa only [measureReal_def, ENNReal.toReal_ofReal hp0] using ht
  exact (not_lt_of_ge hGP) hpG

end PositiveQMetric

#print axioms PositiveQMetric.sequential_finite_prefix
