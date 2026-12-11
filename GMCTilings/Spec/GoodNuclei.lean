import GMCTilings.Spec.Transfer
import GMCTilings.ConeMass.Discharge
import GMCTilings.Voronoi.WalkKernel
import GMCTilings.Voronoi.Cells
import GMCTilings.Limit.WalkLaw
import GMCTilings.Poisson.Kernel

/-!
# Anchor A (`ae_good_nuclei`, T1 Lemma 1.U(b)) from `GMCInput` and `MassBoundsInput` (worker GST-SPEC)

For a Cox pair over the cone, almost surely the configuration lies in GST-W5's measurable `Voronoi.goodSet`, and `ν_h` charges every
ball. Both are measurable events of the field once `gmc` is measurable (`goodIntensity`, `chargesBalls`), so the almost-sure statements
of the inputs, which are for cones on `Ω : Type`, pass to every cone (`Spec.ae_mem_of_forall_type`). On these events the conclusions of
the anchor are GST-W5's `Voronoi.isGoodNuclei_of_mem_goodSet`, `Voronoi.isWalkLaw_of_mem_goodSet` and `Voronoi.rootNucleus_eq`, and the
cell masses: `ν_h(P̄_o) < ∞` since `gmc` is locally finite, and `ν_h(P̄_o) > 0` since `P̄_o` contains a ball around `o`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace GMCTilings

open BouRabeeGwynne ParameterizedWalk HigherDimLQGMetric

variable {d : ℕ}

namespace Spec

/-- The fields at which the Poisson process with intensity `c • M_f` is a.s. good. -/
def goodIntensity (γ c : ℝ) : Set (DistRd d) :=
  {f | pppLaw (ENNReal.ofReal c • gmc γ f : Measure (Euc d)) (Voronoi.goodSet d)ᶜ = 0}

theorem measurableSet_goodIntensity {γ : ℝ} (hg : Measurable (gmc γ : DistRd d → Measure (Euc d))) (c : ℝ) :
    MeasurableSet (goodIntensity (d := d) γ c) :=
  (Poisson.measurable_pppLaw_apply Voronoi.measurableSet_goodSet.compl (measurable_smul_gmc hg _)
    (sigmaFinite_smul_gmc γ c)) (measurableSet_singleton 0)

/-- A countable dense set of centres in `ℝ^d`. -/
def denseCenters (d : ℕ) : Set (Euc d) := (TopologicalSpace.exists_countable_dense (Euc d)).choose

theorem countable_denseCenters : (denseCenters d).Countable :=
  (TopologicalSpace.exists_countable_dense (Euc d)).choose_spec.1

theorem dense_denseCenters : Dense (denseCenters d) :=
  (TopologicalSpace.exists_countable_dense (Euc d)).choose_spec.2

/-- The fields `f` such that `μ_{f,β}` charges every ball (stated on a countable family of balls). -/
def chargesBalls (β : ℝ) : Set (DistRd d) :=
  {f | ∀ z ∈ denseCenters d, ∀ n : ℕ, (gmc β f : Measure (Euc d)) (Metric.ball z (1 / ((n : ℝ) + 1))) ≠ 0}

theorem measurableSet_chargesBalls {β : ℝ} (hg : Measurable (gmc β : DistRd d → Measure (Euc d))) :
    MeasurableSet (chargesBalls (d := d) β) := by
  have : chargesBalls (d := d) β =
      ⋂ z ∈ denseCenters d, ⋂ n : ℕ, {f | (gmc β f : Measure (Euc d)) (Metric.ball z (1 / ((n : ℝ) + 1))) ≠ 0} := by
    ext f
    simp [chargesBalls]
  rw [this]
  refine MeasurableSet.biInter countable_denseCenters fun z _ => MeasurableSet.iInter fun n => ?_
  exact ((Measure.measurable_coe Metric.isOpen_ball.measurableSet).comp hg) (measurableSet_singleton 0).compl

theorem measure_ball_ne_zero_of_mem_chargesBalls {β : ℝ} {f : DistRd d} (hf : f ∈ chargesBalls β) (z : Euc d) {r : ℝ}
    (hr : 0 < r) : (gmc β f : Measure (Euc d)) (Metric.ball z r) ≠ 0 := by
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (half_pos hr)
  obtain ⟨q, hq, hqz⟩ := dense_denseCenters.exists_dist_lt z (half_pos hr)
  refine fun h0 => hf q hq n (measure_mono_null ?_ h0)
  intro x hx
  rw [Metric.mem_ball] at hx ⊢
  calc dist x z ≤ dist x q + dist q z := dist_triangle _ _ _
    _ < r / 2 + r / 2 := by rw [dist_comm q z]; exact add_lt_add (hx.trans hn) hqz
    _ = r := add_halves r

/-- `IsMassBounded` gives a measure that charges every ball. -/
theorem IsMassBounded.measure_ball_ne_zero {M ν : Measure (Euc d)} (h : IsMassBounded M ν) (z : Euc d) {r : ℝ} (hr : 0 < r) :
    ν (Metric.ball z r) ≠ 0 := by
  obtain ⟨C, c, -, hc, hb⟩ := h.bounds ‖z‖
  have hz : z ∈ Metric.closedBall (0 : Euc d) ‖z‖ := by simp
  have hr' : 0 < min r 1 := lt_min hr one_pos
  have hlow := (hb z hz (min r 1) hr' (min_le_right _ _)).2.2
  have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal (c * min r 1 ^ (2 * d + 1)) :=
    ENNReal.ofReal_pos.2 (mul_pos hc (pow_pos hr' _))
  exact (hpos.trans_le (hlow.trans (measure_mono (Metric.ball_subset_ball (min_le_left _ _))))).ne'

/-- For every cone, almost surely the Poisson process with intensity `c • M_h` is good (T1 Lemma 3.2). -/
theorem ae_mem_goodIntensity (hg : GMCInput) (hm : MassBoundsInput) {γ : ℝ} (hγ : InRange d γ) {c : ℝ} (hc : 0 < c)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → DistRd d}
    (H : IsAlphaQuantumCone d (alpha d γ) (kappa d γ) h P) : ∀ᵐ ω ∂P, h ω ∈ goodIntensity γ c := by
  have hd1 : 1 ≤ d := by have := hγ.three_le; omega
  refine ae_mem_of_forall_type hγ.three_le hγ.kappa_pos (measurableSet_goodIntensity (hg.measurable_gmc d γ) c) ?_ H
  intro Ω₀ m₀ P₀ hP₀ h₀ H₀
  filter_upwards [hm d γ hγ Ω₀ m₀ P₀ hP₀ h₀ H₀, ConeMass.coneMassInput_of_gmcInput hg hm d γ hγ Ω₀ m₀ P₀ hP₀ h₀ H₀]
    with ω h1 h2
  exact Voronoi.pppLaw_smul_goodSet_compl hd1 h1 h2 hc

/-- For every cone, almost surely `ν_h` charges every ball (T1 Lemma 3.1). -/
theorem ae_mem_chargesBalls (hg : GMCInput) (hm : MassBoundsInput) {γ : ℝ} (hγ : InRange d γ)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → DistRd d}
    (H : IsAlphaQuantumCone d (alpha d γ) (kappa d γ) h P) : ∀ᵐ ω ∂P, h ω ∈ chargesBalls (alpha d γ) := by
  refine ae_mem_of_forall_type hγ.three_le hγ.kappa_pos (measurableSet_chargesBalls (hg.measurable_gmc d (alpha d γ))) ?_ H
  intro Ω₀ m₀ P₀ hP₀ h₀ H₀
  filter_upwards [hm d γ hγ Ω₀ m₀ P₀ hP₀ h₀ H₀] with ω h1
  exact fun z _ n => IsMassBounded.measure_ball_ne_zero h1 z Nat.one_div_pos_of_nat

/-- For a Cox pair over the cone, almost surely the configuration is in `Voronoi.goodSet`. -/
theorem ae_mem_goodSet (hg : GMCInput) (hm : MassBoundsInput) {γ : ℝ} (hγ : InRange d γ)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → DistRd d}
    (H : IsAlphaQuantumCone d (alpha d γ) (kappa d γ) h P) {ε : ℝ} (hε : 0 < ε) {N : Ω → Config (Euc d)}
    (hN : IsCoxGiven h N (poissonIntensity γ ε) P) : ∀ᵐ ω ∂P, N ω ∈ Voronoi.goodSet d := by
  have h1 := hN.joint univ (Voronoi.goodSet d)ᶜ MeasurableSet.univ Voronoi.measurableSet_goodSet.compl
  have h2 : ∫⁻ ω in h ⁻¹' univ, pppLaw (poissonIntensity γ ε (h ω)) (Voronoi.goodSet d)ᶜ ∂P = 0 := by
    rw [preimage_univ, Measure.restrict_univ]
    refine (lintegral_congr_ae ?_).trans lintegral_zero
    filter_upwards [ae_mem_goodIntensity hg hm hγ (inv_pos.2 hε) H] with ω hω
    exact hω
  rw [h2, preimage_univ, univ_inter] at h1
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h1] with ω hω
  simpa using hω

end Spec

/-- Anchor A (`ae_good_nuclei`), from `GMCInput` and `MassBoundsInput`. -/
theorem Spec.ae_good_nuclei_of_inputs (hg : GMCInput) (hm : MassBoundsInput) {γ : ℝ} (hγ : InRange d γ) {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {h : Ω → DistRd d} (H : IsAlphaQuantumCone d (alpha d γ) (kappa d γ) h P)
    {ε : ℝ} (hε : 0 < ε) {N : Ω → Config (Euc d)} (hN : IsCoxGiven h N (poissonIntensity γ ε) P) :
    ∀ᵐ ω ∂P, (nuclei (N ω)).Countable ∧ (nuclei (N ω)).Nonempty ∧
      (∀ R : ℝ, (nuclei (N ω) ∩ Metric.ball 0 R).Finite) ∧
      (∀ v ∈ nuclei (N ω), Bornology.IsBounded (voronoiCell (nuclei (N ω)) v)) ∧
      (∀ v ∈ nuclei (N ω), voronoiPi (nuclei (N ω)) v ≠ 0 ∧ voronoiPi (nuclei (N ω)) v ≠ ⊤) ∧
      (∃! o, o ∈ nuclei (N ω) ∧ (0 : Euc d) ∈ voronoiCell (nuclei (N ω)) o) ∧
      IsWalkLaw (nuclei (N ω)) (rootNucleus (nuclei (N ω))) (walkTrajLaw (nuclei (N ω))) ∧
      rootRatio (gmc (alpha d γ) (h ω)) (nuclei (N ω)) ≠ 0 ∧
      rootRatio (gmc (alpha d γ) (h ω)) (nuclei (N ω)) ≠ ⊤ := by
  have hd1 : 1 ≤ d := by have := hγ.three_le; omega
  filter_upwards [Spec.ae_mem_goodSet hg hm hγ H hε hN, Spec.ae_mem_chargesBalls hg hm hγ H] with ω hG hB
  set S := nuclei (N ω) with hSdef
  have hS : IsGoodNuclei S := Voronoi.isGoodNuclei_of_mem_goodSet hd1 hG
  obtain ⟨hoS, -⟩ := hS.root_mem
  set o := rootNucleus S with hodef
  have hb := hS.bounded_cell o hoS
  have hLF := Spec.isLocallyFiniteMeasure_gmc (alpha d γ) (h ω)
  have hfin : (gmc (alpha d γ) (h ω) : Measure (Euc d)) (voronoiCell S o) ≠ ⊤ :=
    (Metric.isCompact_of_isClosed_isBounded (isClosed_voronoiCell _ _) hb).measure_lt_top.ne
  have hpos : (gmc (alpha d γ) (h ω) : Measure (Euc d)) (voronoiCell S o) ≠ 0 := by
    obtain ⟨ρ, hρ, hsep⟩ := Voronoi.exists_separation (Voronoi.locFin_of_mem_goodSet hG) o
    refine fun h0 => Spec.measure_ball_ne_zero_of_mem_chargesBalls hB o (half_pos hρ) (measure_mono_null ?_ h0)
    exact Metric.ball_subset_closedBall.trans (Voronoi.closedBall_subset_voronoiCell hsep)
  refine ⟨hS.countable, ?_, fun R => (hS.locallyFinite R).subset (inter_subset_inter_right _ Metric.ball_subset_closedBall),
    hS.bounded_cell, fun v hv => ⟨hS.pi_ne_zero v hv, hS.pi_ne_top v hv⟩, hS.existsUnique_root, ?_, ?_, ?_⟩
  · obtain ⟨o', ⟨ho', -⟩, -⟩ := hS.existsUnique_root
    exact ⟨o', ho'⟩
  · rw [hodef, Voronoi.rootNucleus_eq hd1 hG]
    exact Voronoi.isWalkLaw_of_mem_goodSet hd1 hG
  · rw [rootRatio, ← hodef, Ne, ENNReal.div_eq_zero_iff, not_or]
    exact ⟨hS.pi_ne_zero o hoS, hfin⟩
  · rw [rootRatio, ← hodef, Ne, ENNReal.div_eq_top, not_or, not_and_or, not_and_or]
    exact ⟨Or.inr hpos, Or.inl (hS.pi_ne_top o hoS)⟩

end GMCTilings
