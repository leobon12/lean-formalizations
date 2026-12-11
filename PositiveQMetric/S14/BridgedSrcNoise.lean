import PositiveQMetric.S11.NoiseKeepingWN
import PositiveQMetric.S11.NoiseKeepingHstage
import PositiveQMetric.S14.BridgedReplica

/-!
# The source model's retained noise coordinates determine its white noise

PositiveQMetric's source noise model (`S11.srcModel`, PR-SV-11) retains, for every rational stage,
dense coordinates of the noise restricted to each stage region. The stage with no buffer has the
whole space-scale space as its complementary region, so its coordinates are dense coordinates of
the whole noise. By Doob–Dynkin through the completion (`S11.exists_ae_eq_comp_of_wnsComplete_real`)
every white-noise value is almost surely a measurable function of the retained coordinates
(`exists_srcWhiteNoiseCoords`). This is the requirement of SV-15.1 (IF-09's IMPRECISE note): the
conditioning noise determines the field.

Consequences for every noise-keeping coupling of the source model:
* `srcWc d`: a measurable white noise on the coordinate space with
  `srcWc d g ∘ srcNoise = srcW d g` a.s.;
* `isWhiteNoise_srcWc`: it is a white noise under the law of the retained coordinates, hence
  (`noiseLim_law`) under the law of the coupling's limiting noise.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace PositiveQMetric.S14

open S11

variable (d : ℕ) [NeZero d]

/-- The stage with no buffer. -/
def emptyStage : RatStage d := ⟨0, (Fin.elim0, 0)⟩

omit [NeZero d] in
theorem mem_supportedNoiseVectors_emptyStage (g : WhiteNoiseIndex d) :
    g ∈ supportedNoiseVectors (stageRegion (emptyStage d) none) := by
  change ∀ᵐ q ∂(volume : Measure (ℝ × Space d)), q ∉ stageRegion (emptyStage d) none → g q = 0
  refine Eventually.of_forall fun q hq => absurd ?_ hq
  simp [stageRegion, fineBlockRegion, emptyStage]

/-- The retained coordinates of the stage with no buffer. -/
def emptyStageCoords (w : ℕ → ℝ) : ℕ → ℝ :=
  fun n => w (Encodable.encode (Sum.inl ⟨emptyStage d, none, n⟩ : NIdx d))

omit [NeZero d] in
theorem measurable_emptyStageCoords : Measurable (emptyStageCoords d) :=
  measurable_pi_iff.mpr fun _ => measurable_pi_apply _

/-- **The retained coordinates determine the white noise.** -/
theorem exists_srcWhiteNoiseCoords :
    ∃ Wc : WhiteNoiseIndex d → (ℕ → ℝ) → ℝ, (∀ g, Measurable (Wc g)) ∧
      ∀ g, (fun ω => Wc g (fun n => srcNoise d n ω)) =ᵐ[srcP] srcW d g := by
  have key : ∀ g : WhiteNoiseIndex d, ∃ Γ : (ℕ → ℝ) → ℝ, Measurable Γ ∧
      srcW d g =ᵐ[srcP] Γ ∘ fun ω n => srcW d (stageCoord d (emptyStage d) none n) ω := by
    intro g
    have hX : Measurable fun ω n => srcW d (stageCoord d (emptyStage d) none n) ω :=
      measurable_pi_iff.mpr fun n => (srcW_spec d).measurable _
    refine exists_ae_eq_comp_of_wnsComplete_real hX ?_
    rw [← stageCoord_spec d (emptyStage d) none]
    have h1 : Measurable[MeasurableSpace.comap
        (fullNoiseRestriction (srcW d) (stageRegion (emptyStage d) none)) MeasurableSpace.pi]
        (srcW d g) := by
      have h0 := (measurable_pi_apply (⟨g, mem_supportedNoiseVectors_emptyStage d g⟩ :
        supportedNoiseVectors (stageRegion (emptyStage d) none))).comp
          (comap_measurable (m := MeasurableSpace.pi)
            (fullNoiseRestriction (srcW d) (stageRegion (emptyStage d) none)))
      exact h0
    exact h1.mono (HigherDimLQGMetric.le_wnsComplete
      (measurable_pi_iff.mpr fun f => (srcW_spec d).measurable _).comap_le) le_rfl
  choose Γ hΓ hae using key
  refine ⟨fun g w => Γ g (emptyStageCoords d w), fun g => (hΓ g).comp
    (measurable_emptyStageCoords d), fun g => ?_⟩
  filter_upwards [hae g] with ω hω
  rw [hω]
  change Γ g (emptyStageCoords d _) = Γ g _
  congr 1
  funext n
  simp only [emptyStageCoords, srcNoise_encode]
  rfl

/-- A measurable white noise on the coordinate space. -/
def srcWc : WhiteNoiseIndex d → (ℕ → ℝ) → ℝ := (exists_srcWhiteNoiseCoords d).choose

theorem measurable_srcWc (g : WhiteNoiseIndex d) : Measurable (srcWc d g) :=
  (exists_srcWhiteNoiseCoords d).choose_spec.1 g

theorem srcWc_ae (g : WhiteNoiseIndex d) :
    (fun ω => srcWc d g (fun n => srcNoise d n ω)) =ᵐ[srcP] srcW d g :=
  (exists_srcWhiteNoiseCoords d).choose_spec.2 g

/-- The law of the retained noise coordinates. -/
def srcNoiseLaw : Measure (ℕ → ℝ) := srcP.map fun ω n => srcNoise d n ω

theorem measurable_srcNoiseVec : Measurable fun ω n => srcNoise d n ω :=
  measurable_pi_iff.mpr fun n => measurable_srcNoise d n

/-- **`srcWc` is a white noise under the law of the retained coordinates.** -/
theorem isWhiteNoise_srcWc : IsWhiteNoise (srcNoiseLaw d) (srcWc d) where
  measurable g := measurable_srcWc d g
  hasLaw f c := by
    have h := (srcW_spec d).hasLaw f c
    have hm : Measurable fun w => ∑ i, c i * srcWc d (f i) w :=
      Finset.measurable_sum _ fun i _ => (measurable_srcWc d (f i)).const_mul (c i)
    refine ⟨hm.aemeasurable, ?_⟩
    rw [srcNoiseLaw, Measure.map_map hm (measurable_srcNoiseVec d), ← h.map_eq]
    refine Measure.map_congr ?_
    filter_upwards [ae_all_iff.mpr fun i => srcWc_ae d (f i)] with ω hω
    simp only [Function.comp_apply]
    exact Finset.sum_congr rfl fun i _ => by rw [hω i]

end PositiveQMetric.S14

#print axioms PositiveQMetric.S14.exists_srcWhiteNoiseCoords
#print axioms PositiveQMetric.S14.isWhiteNoise_srcWc
