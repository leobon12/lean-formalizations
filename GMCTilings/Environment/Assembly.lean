import GMCTilings.Environment.Ergodicity
import GMCTilings.Voronoi.CellMass

/-!
# Block I assembled: `ClockLawInput` from Lemma 6.2 and Theorem 6.5

* `HomogeneousMassTransportInput`: T5 Lemma 6.2, the homogeneous mass transport (6.7), for every realization of the cone and its
  unit-intensity Poisson process.
* `TranslationTrivialityInput`: T5 Theorem 6.5, a bounded invariant function of the decorated cone is a.s. constant.
* `jumpStationaryInput_of_homogeneous`: Proposition 6.3 (through (6.8)).
* `jumpErgodicInput_of_translationTriviality`: Proposition 6.6(a).
* `clockLawInput_of_inputs`: **T6 Lemma 7.1 as `ClockLawInput`**.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace GMCTilings.Environment

open GMCTilings GMCTilings.Voronoi BouRabeeGwynne HigherDimLQGMetric

/-- **Input (T5 Lemma 6.2): homogeneous mass transport (6.7)**, for every realization of the cone and its process. Block I derives it
from `RerootingInput` through the root exchange (Lemma 6.I) and the symmetric resolvent of the LBM (Lemma 6.1). -/
def HomogeneousMassTransportInput : Prop :=
  ∀ (d : ℕ) (γ : ℝ), InRange d γ → ∀ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
    (h : Ω → DistRd d), IsAlphaQuantumCone d (alpha d γ) (kappa d γ) h P →
    ∀ N : Ω → Config (Euc d), IsCoxGiven h N (gmc γ) P → HomogeneousMassTransport γ P h N

/-- **Input (T5 Theorem 6.5): translation triviality**, for every realization of the cone and its process. Block I derives it from
`RerootingInput` and `ExteriorTailInput` (with the mean ergodic theorem along the LBM and the exterior clocks). -/
def TranslationTrivialityInput : Prop :=
  ∀ (d : ℕ) (γ : ℝ), InRange d γ → ∀ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
    (h : Ω → DistRd d), IsAlphaQuantumCone d (alpha d γ) (kappa d γ) h P →
    ∀ N : Ω → Config (Euc d), IsCoxGiven h N (gmc γ) P → TranslationTriviality γ P h N

variable {d : ℕ}

/-- Under the mass bounds of Lemma 3.1, every ball has positive `ν`-mass. -/
lemma measure_ball_ne_zero_of_massBounded {M ν : Measure (Euc d)} (hmb : IsMassBounded M ν) (z : Euc d) {r : ℝ}
    (hr : 0 < r) : ν (Metric.ball z r) ≠ 0 := by
  obtain ⟨C, c, -, hc, hb⟩ := hmb.bounds ‖z‖
  have hz : z ∈ Metric.closedBall (0 : Euc d) ‖z‖ := by simp
  set r' := min r 1
  have hr' : 0 < r' := lt_min hr one_pos
  have h1 := (hb z hz r' hr' (min_le_right _ _)).2.2
  have hpos : 0 < ENNReal.ofReal (c * r' ^ (2 * d + 1)) := by
    rw [ENNReal.ofReal_pos]; positivity
  exact (lt_of_lt_of_le hpos (h1.trans (measure_mono (Metric.ball_subset_ball (min_le_left _ _))))).ne'

/-- The cells of the cone's tessellation have positive `ν_h`-mass, almost surely. -/
lemma ae_cellMass_ne_zero (hmass : MassBoundsInput) (hconeM : ConeMassInput) {γ : ℝ} (hγ : InRange d γ)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → DistRd d}
    (hc : IsAlphaQuantumCone d (alpha d γ) (kappa d γ) h P) {N : Ω → Config (Euc d)} (hcox : IsCoxGiven h N (gmc γ) P) :
    ∀ᵐ ω ∂P, ∀ v ∈ nuclei (N ω), gmc (alpha d γ) (h ω) (voronoiCell (nuclei (N ω)) v) ≠ 0 := by
  have hd := one_le_of_inRange hγ
  filter_upwards [ae_mem_goodSet hmass hconeM hγ hc hcox, hmass d γ hγ Ω inferInstance P inferInstance h hc]
    with ω hω hmb v hv
  have hplane : ∀ (u : Euc d) (a : ℝ), u ≠ 0 → gmc (alpha d γ) (h ω) {x | inner ℝ u x = a} = 0 :=
    fun u a hu => (hmb.hyperplane u a hu).2
  exact (cell_mass_of_mem_goodSet hd hω (fun z r hr => measure_ball_ne_zero_of_massBounded hmb z hr) hplane hv).1.ne'

/-- **T5 Proposition 6.3** for every realization, from Lemma 6.2. -/
theorem jumpStationaryInput_of_homogeneous (hgmcI : GMCInput) (hmass : MassBoundsInput) (hconeM : ConeMassInput)
    (hnorm : NormalizerInput) (hHMT : HomogeneousMassTransportInput) : JumpStationaryInput := by
  intro d γ hγ Ω mΩ P hP h hc N hcox
  have hd := one_le_of_inRange hγ
  exact invariant_jumpLaw_of_vertexMassTransport hd hc.measurable (hgmcI.measurable_gmc d (alpha d γ)) hcox.measurable
    (ae_mem_goodSet hmass hconeM hγ hc hcox) (hnorm d γ hγ Ω mΩ P hP h hc).1.ne'
    (vertexMassTransport_of_homogeneous hd (ae_mem_goodSet hmass hconeM hγ hc hcox)
      (ae_cellMass_ne_zero hmass hconeM hγ hc hcox) (hHMT d γ hγ Ω mΩ P hP h hc N hcox))

/-- **T5 Proposition 6.6(a)** for every realization, from Theorem 6.5 and Proposition 6.3. -/
theorem jumpErgodicInput_of_translationTriviality (hgmcI : GMCInput) (hmass : MassBoundsInput) (hconeM : ConeMassInput)
    (hpois : PoissonInput) (hnorm : NormalizerInput) (hS : JumpStationaryInput) (hTT : TranslationTrivialityInput) :
    JumpErgodicInput := by
  intro d γ hγ Ω mΩ P hP h hc N hcox
  have hd := one_le_of_inRange hγ
  obtain ⟨hZ0, hZt⟩ := hnorm d γ hγ Ω mΩ P hP h hc
  exact harmonicConst_of_translationTriviality hd hc.measurable (hgmcI.measurable_gmc d (alpha d γ)) hcox.measurable
    (ae_mem_goodSet hmass hconeM hγ hc hcox) (lintegral_jumpWeight_eq_normalizer hgmcI hpois hmass hconeM hγ hc hcox)
    hZ0.ne' hZt.ne (hS d γ hγ Ω mΩ P hP h hc N hcox) (hTT d γ hγ Ω mΩ P hP h hc N hcox)

/-- **T6 Lemma 7.1 (Remark 7.4.a(b)) as `ClockLawInput`**, from T5 Lemma 6.2 and Theorem 6.5 and the field inputs. -/
theorem clockLawInput_of_inputs (hgmcI : GMCInput) (hmass : MassBoundsInput) (hconeM : ConeMassInput)
    (hpois : PoissonInput) (hnorm : NormalizerInput) (hHMT : HomogeneousMassTransportInput)
    (hTT : TranslationTrivialityInput) : ClockLawInput :=
  have hS := jumpStationaryInput_of_homogeneous hgmcI hmass hconeM hnorm hHMT
  clockLawInput_of_jump hgmcI hmass hconeM hpois hnorm hS
    (jumpErgodicInput_of_translationTriviality hgmcI hmass hconeM hpois hnorm hS hTT)

end GMCTilings.Environment
