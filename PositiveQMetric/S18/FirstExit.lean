import PositiveQMetric.Metric.Internal
import PositiveQMetric.S18.Inputs
import LQGMetric.Metric.InternalOps

/-!
# First-exit calculus for SV-18.7

Lemma 13.30, display (13.23), paper text lines 4275–4302. A continuous path
can be stopped at the first exit of an open buffer: the stopped image lies in
the closed buffer, and its endpoint lies on the frontier. This avoids claiming
that the first contact with an open exit target belongs to that target.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology LQGMetric.MetricGeometry
open scoped ENNReal NNReal
namespace PositiveQMetric

/-- The precise first-exit prefix used in SV-18.7. -/
theorem first_exit_prefix {X : Type*} [TopologicalSpace X]
    {P : ℝ → X} {a b : ℝ} (hc : ContinuousOn P (Icc a b))
    {U : Set X} (hU : IsOpen U) (ha : P a ∈ U)
    (hexit : ∃ t ∈ Icc a b, P t ∉ U) :
    ∃ s ∈ Icc a b, P s ∈ frontier U ∧ MapsTo P (Icc a s) (closure U) := by
  obtain ⟨s, hs, hsout, hfirst⟩ :=
    exists_first_hit hc hU.isClosed_compl hexit
  have has : a < s := by
    apply lt_of_le_of_ne hs.1
    intro heq
    exact hsout (heq ▸ ha)
  have hprior : ∀ t ∈ Ico a s, P t ∈ U := by
    intro t ht
    exact not_not.mp (hfirst t ht)
  have hsub : Ico a s ⊆ Icc a b := fun t ht => ⟨ht.1, ht.2.le.trans hs.2⟩
  have : NeBot (𝓝[Ico a s] s) := by
    rw [nhdsWithin_Ico_eq_nhdsLT has]
    infer_instance
  have hlimit := ((hc s hs).mono hsub).tendsto
  have hpriorEv : ∀ᶠ t in 𝓝[Ico a s] s, P t ∈ U := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact hprior t ht
  have hclosure : P s ∈ closure U :=
    mem_closure_of_tendsto hlimit hpriorEv
  refine ⟨s, hs, ⟨hclosure, ?_⟩, fun t ht => ?_⟩
  · simpa only [hU.interior_eq, mem_compl_iff] using hsout
  · rcases lt_or_eq_of_le ht.2 with hts | rfl
    · exact subset_closure (hprior t ⟨ht.1, hts⟩)
    · exact hclosure

/-- A path shorter than an exit barrier cannot leave the open buffer.
The cost from its initial point to a first-exit contact is bounded by its
actual full variation length. -/
theorem curve_stays_of_exit_barrier {X : Type*} [TopologicalSpace X]
    (D : ExtMetric X) (hambient : Continuous D.val)
    {P : ℝ → X} {a b : ℝ} (hP : D.IsCurve P a b)
    {U T : Set X} (hU : IsOpen U) (ha : P a ∈ U) (hfront : frontier U ⊆ T)
    {B : ℝ≥0∞} (hbar : ∀ y ∈ T, B ≤ D (P a, y)) (hcost : D.len P a b < B) :
    MapsTo P (Icc a b) U := by
  have hc : ContinuousOn P (Icc a b) := hambient.comp_continuousOn hP.2
  by_contra hnot
  change ¬ (∀ t ∈ Icc a b, P t ∈ U) at hnot
  push Not at hnot
  obtain ⟨t, ht, htexit⟩ := hnot
  obtain ⟨s, hs, hsfront, -⟩ := first_exit_prefix hc hU ha ⟨t, ht, htexit⟩
  have hle : D (P a, P s) ≤ D.len P a b :=
    (D.le_len P hs.1).trans (curveLength_mono (D.pt ∘ P) le_rfl hs.2)
  exact (not_lt_of_ge (hbar (P s) (hfront hsfront))) (hle.trans_lt hcost)

/-- The global and constrained endpoint distances agree below the exit
barrier. The open buffer has its entire frontier inside the open exit set,
and its closure is contained in the closed constraint. -/
theorem constrained_eq_global_of_below_exit_barrier
    {X : Type*} [TopologicalSpace X] (D : ExtMetric X)
    (hlength : S18LengthMetricInput D) (hambient : Continuous D.val)
    (K U T : Set X) (hU : IsOpen U) (hUK : closure U ⊆ K)
    (hfront : frontier U ⊆ T) (x y : K) (hx : (x : X) ∈ U)
    {B : ℝ≥0∞} (hbar : ∀ z ∈ T, B ≤ D (x, z))
    (hxy : D (x, y) < B) : D.internal K (x, y) = D (x, y) := by
  refine le_antisymm ?_ (D.le_internal K (x, y))
  apply ENNReal.le_of_forall_pos_le_add
  intro η hη hfinite
  obtain ⟨ε, hε, hgap⟩ := ENNReal.lt_iff_exists_add_pos_lt.mp hxy
  let δ : ℝ≥0 := min η ε
  have hδ : 0 < δ := lt_min hη hε
  have hδ0 : (δ : ℝ≥0∞) ≠ 0 := by exact_mod_cast hδ.ne'
  have hδε : (δ : ℝ≥0∞) ≤ (ε : ℝ≥0∞) := by exact_mod_cast min_le_right η ε
  have hδη : (δ : ℝ≥0∞) ≤ (η : ℝ≥0∞) := by exact_mod_cast min_le_left η ε
  have hnear : D.internal univ (⟨x, mem_univ _⟩, ⟨y, mem_univ _⟩) <
      D (x, y) + δ := by
    rw [D.internal_univ hlength]
    exact ENNReal.lt_add_right hfinite.ne hδ0
  rw [D.internal_eq_iInf_len] at hnear
  simp only [iInf_lt_iff] at hnear
  obtain ⟨P, a, b, hP, -, hstart, hend, hcost⟩ := hnear
  have hcostB : D.len P a b < B := hcost.trans
    ((add_le_add le_rfl hδε).trans_lt hgap)
  have hstay : MapsTo P (Icc a b) U := by
    apply curve_stays_of_exit_barrier D hambient hP hU
      (by simpa only [hstart] using hx) hfront _ hcostB
    simpa only [hstart] using hbar
  have hK : MapsTo P (Icc a b) K := fun t ht => hUK (subset_closure (hstay ht))
  have hdist : D.internal K (x, y) ≤ D.len P a b := by
    simpa only [hstart, hend] using D.internal_le_len K hP hK
  exact hdist.trans (hcost.le.trans (add_le_add le_rfl hδη))

/-- SV-18.7: equality of global and closed-constrained exit infima. This is
an infimum over the whole target; no fixed-target distance equality is claimed.
An auxiliary open buffer with frontier strictly inside the exit target gives
a valid stopped endpoint even when the first contact with the target is not
itself in that open target. -/
theorem exit_inf_eq_constrained_exit_inf
    {X : Type*} [TopologicalSpace X] (D : ExtMetric X)
    (hlength : S18LengthMetricInput D) (hambient : Continuous D.val)
    (K U T : Set X) (hU : IsOpen U) (hUK : closure U ⊆ K)
    (hfront : frontier U ⊆ T) (hTK : T ⊆ K)
    (x : K) (hx : (x : X) ∈ U) :
    (⨅ y ∈ T, D (x, y)) = ⨅ (y : K) (_ : (y : X) ∈ T), D.internal K (x, y) := by
  apply le_antisymm
  · exact le_iInf fun y => le_iInf fun hy =>
      (iInf_le_of_le (y : X) (iInf_le_of_le hy le_rfl)).trans (D.le_internal K (x, y))
  · refine le_iInf fun y => le_iInf fun hy => ?_
    apply ENNReal.le_of_forall_pos_le_add
    intro ε hε hfinite
    have hε0 : (ε : ℝ≥0∞) ≠ 0 := by exact_mod_cast hε.ne'
    have hnear : D.internal univ (⟨x, mem_univ _⟩, ⟨y, mem_univ _⟩) <
        D (x, y) + ε := by
      rw [D.internal_univ hlength]
      exact ENNReal.lt_add_right hfinite.ne hε0
    rw [D.internal_eq_iInf_len] at hnear
    simp only [iInf_lt_iff] at hnear
    obtain ⟨P, a, b, hP, -, hstart, hend, hcost⟩ := hnear
    have hc : ContinuousOn P (Icc a b) := hambient.comp_continuousOn hP.2
    by_cases hstay : MapsTo P (Icc a b) U
    · have hPK : MapsTo P (Icc a b) K := fun t ht => hUK (subset_closure (hstay ht))
      have hdist : D.internal K (x, ⟨y, hTK hy⟩) ≤ D.len P a b := by
        simpa only [hstart, hend] using D.internal_le_len K hP hPK
      have hinf : (⨅ (z : K) (_ : (z : X) ∈ T), D.internal K (x, z)) ≤
          D.internal K (x, ⟨y, hTK hy⟩) :=
        iInf_le_of_le ⟨y, hTK hy⟩ (iInf_le_of_le hy le_rfl)
      exact hinf.trans (hdist.trans hcost.le)
    · have hexit : ∃ t ∈ Icc a b, P t ∉ U := by
        simpa only [MapsTo, not_forall, exists_prop] using hstay
      obtain ⟨s, hs, hsf, hprefix⟩ :=
        first_exit_prefix hc hU (by simpa only [hstart] using hx) hexit
      have hPsK : P s ∈ K := hUK (hprefix (right_mem_Icc.mpr hs.1))
      have hcurve : D.IsCurve P a s :=
        ⟨hs.1, hP.2.mono (Icc_subset_Icc le_rfl hs.2)⟩
      have hPK : MapsTo P (Icc a s) K := fun t ht => hUK (hprefix ht)
      have hdist : D.internal K (x, ⟨P s, hPsK⟩) ≤ D.len P a s := by
        simpa only [hstart] using D.internal_le_len K hcurve hPK
      have hinf : (⨅ (y : K) (_ : (y : X) ∈ T), D.internal K (x, y)) ≤
          D.internal K (x, ⟨P s, hPsK⟩) :=
        iInf_le_of_le ⟨P s, hPsK⟩ (iInf_le_of_le (hfront hsf) le_rfl)
      exact hinf.trans (hdist.trans
        ((curveLength_mono (D.pt ∘ P) le_rfl hs.2).trans hcost.le))

end PositiveQMetric

#print axioms PositiveQMetric.first_exit_prefix
#print axioms PositiveQMetric.curve_stays_of_exit_barrier
#print axioms PositiveQMetric.constrained_eq_global_of_below_exit_barrier
#print axioms PositiveQMetric.exit_inf_eq_constrained_exit_inf
