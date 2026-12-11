import PositiveQMetric.S03.Decomposition
import PositiveQMetric.S03.Quantile
import PositiveQMetric.S03.NiceGeometry
import HigherDimLFPP.Exist.Sites

/-!
# Good fine edges and nice labels

SV-03.6–7: paper (3.3) and the common successive component construction,
text lines 770–792. Exterior labels are modified before niceness is formed.
The shared extended distance is used in the characterization below; real
distances in the definition have joined endpoints in their convex edge cube.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set
open HigherDimLFPP HigherDimLFPP.Perc
open HigherDimLFPP.DGZ (latPt obox cbox nbr)
open scoped NNReal ENNReal

namespace PositiveQMetric

/-- Literal level-`m` good-edge event, with deterministic exterior modification. -/
def meshGood {d : ℕ} {Ω : Type*} (ξ : ℝ) (F : Ω → C(Space d, ℝ))
    (s b : ℝ) (Wplus : Set (Space d)) (v : Zd d) : Set Ω :=
  {ω | latPt s v ∉ Wplus ∨ ∀ v', LAdj v v' →
    lfppDistOn ξ (F ω) (obox (latPt s v) (2 * s)) (latPt s v) (latPt s v') ≤ s * b}

/-- Niceness means goodness here and at every finer site in the physical `3s` cube. -/
def meshNice {d : ℕ} {Ω : Type*} (Good Fine : Zd d → Set Ω) (v : Zd d) : Set Ω :=
  Good v ∩ ⋂ w : {w : Zd d // WithinInf 6 w (2 • v)}, Fine w.1

theorem meshNice_sites {d : ℕ} {Ω : Type*} (Good Fine : Zd d → Set Ω) (ω : Ω) :
    {v | ω ∈ meshNice Good Fine v} = NiceSitesOf {v | ω ∈ Good v} {v | ω ∈ Fine v} := by
  ext v
  simp only [meshNice, NiceSitesOf, mem_inter_iff, mem_iInter, mem_setOf_eq, Subtype.forall]

/-- Existing closed-site locality applies with an arbitrary inspection set. -/
theorem meshGood_compl_eq {d : ℕ} {Ω : Type*} (ξ : ℝ) (F : Ω → C(Space d, ℝ))
    (s b : ℝ) (Wplus : Set (Space d)) (v : Zd d) :
    (meshGood ξ F s b Wplus v)ᶜ = {ω | latPt s v ∈ Wplus} ∩
      DGZ.closedSite ξ (fun x ω => F ω x) s b ‖latPt s v‖ v := by
  ext ω
  simp only [meshGood, mem_compl_iff, mem_setOf_eq, not_or, not_forall,
    not_le, mem_inter_iff, DGZ.closedSite, DGZ.SiteClosed, not_not]
  constructor
  · rintro ⟨hin, v', hv', hd⟩
    exact ⟨hin, fun i => DGZ.abs_apply_le_norm _ _, v', hv', hd⟩
  · rintro ⟨hin, _, v', hv', hd⟩
    exact ⟨hin, v', hv', hd⟩

/-- Each label is measurable for the field restricted to its own edge cube. -/
theorem meshGood_local {d : ℕ} {Ω : Type*} (ξ : ℝ) (F : Ω → C(Space d, ℝ))
    {s : ℝ} (hs : 0 < s) (b : ℝ) (Wplus : Set (Space d)) (v : Zd d) :
    MeasurableSet[MeasurableSpace.comap
      (fun ω (x : cbox (latPt s v) (2 * s)) => F ω x) MeasurableSpace.pi]
      (meshGood ξ F s b Wplus v) := by
  apply MeasurableSet.of_compl
  rw [meshGood_compl_eq]
  exact (MeasurableSet.const _).inter
    (DGZ.measurableSet_closedSite_comap (fun ω => (F ω).continuous) hs ξ b _ v)

theorem measurableSet_meshGood {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (ξ : ℝ) (F : Ω → C(Space d, ℝ)) (hF : Measurable F)
    {s : ℝ} (hs : 0 < s) (b : ℝ) (Wplus : Set (Space d)) (v : Zd d) :
    MeasurableSet (meshGood ξ F s b Wplus v) := by
  have hY : Measurable (fun ω (x : cbox (latPt s v) (2 * s)) => F ω x) :=
    measurable_pi_iff.mpr fun x =>
      (ContinuousMap.measurable_eval (x : Space d)).comp hF
  apply hY.comap_le
  exact meshGood_local ξ F hs b Wplus v

theorem measurableSet_meshNice {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (Good Fine : Zd d → Set Ω) (hG : ∀ v, MeasurableSet (Good v))
    (hF : ∀ v, MeasurableSet (Fine v)) (v : Zd d) :
    MeasurableSet (meshNice Good Fine v) :=
  (hG v).inter (MeasurableSet.iInter fun w => hF w.1)

/-- The two-level bad probability is exactly the stated `1+13^d` union bound. -/
theorem meshNice_failure {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (Good Fine : Zd d → Set Ω) {p : ℝ≥0∞}
    (hG : ∀ v, P (Good v)ᶜ ≤ p) (hF : ∀ v, P (Fine v)ᶜ ≤ p) (v : Zd d) :
    P (meshNice Good Fine v)ᶜ ≤ (1 + (13 : ℝ≥0∞) ^ d) * p := by
  classical
  have heq : (meshNice Good Fine v)ᶜ = (Good v)ᶜ ∪
      ⋃ w ∈ boxF (2 • v) 6, (Fine w)ᶜ := by
    ext ω
    simp only [meshNice, mem_compl_iff, mem_inter_iff, mem_iInter, not_and_or,
      not_forall, mem_union, mem_iUnion, mem_boxF, Subtype.exists]
    norm_num
  rw [heq]
  calc P ((Good v)ᶜ ∪ ⋃ w ∈ boxF (2 • v) 6, (Fine w)ᶜ)
      ≤ P (Good v)ᶜ + P (⋃ w ∈ boxF (2 • v) 6, (Fine w)ᶜ) := measure_union_le _ _
    _ ≤ p + ∑ w ∈ boxF (2 • v) 6, P (Fine w)ᶜ :=
      add_le_add (hG v) (measure_biUnion_finset_le _ _)
    _ ≤ p + ∑ _w ∈ boxF (2 • v) 6, p :=
      add_le_add le_rfl (Finset.sum_le_sum fun w _ => hF w)
    _ = (1 + (13 : ℝ≥0∞) ^ d) * p := by
      rw [Finset.sum_const, nsmul_eq_mul, card_boxF_ennreal]
      norm_num
      ring

/-- The labels have finite bad support on every outcome, not merely almost surely. -/
theorem meshGood_bad_subset {d : ℕ} {Ω : Type*} (ξ : ℝ)
    (F : Ω → C(Space d, ℝ)) (s b : ℝ) (Wplus : Set (Space d)) (ω : Ω) :
    {v | ω ∉ meshGood ξ F s b Wplus v} ⊆ {v | latPt s v ∈ Wplus} := by
  intro v hv
  by_contra h
  exact hv (Or.inl h)

/-- Fine-field process scaling transfers the complete internal-distance functional. -/
theorem fine_neighbor_distance_law {d : ℕ} (hd : 3 ≤ d) {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {ρ : Mollifier d}
    {H X : ℝ≥0 → Ω → C(Space d, ℝ)} {F : CutoffPair → Ω → C(Space d, ℝ)}
    (h210 : ConvolutionDecompositionInput P ρ H X F)
    (hsym : ConvolutionSymmetryInput P X) {m n : ℕ} (hmn : m ≤ n)
    (ξ : ℝ) (v : Zd d) (i : Fin d) (neg : Bool) :
    IdentDistrib (fun ω => lfppDistOn ξ (F (natCutoffs m n hmn) ω)
      (obox (latPt (rscale m) v) (2 * rscale m))
      (latPt (rscale m) v) (latPt (rscale m) (nbr v i neg)))
      (fun ω => rscale m * pointDistance ξ (fun k => X k) (n - m) ω) P P := by
  let i₀ : Fin d := ⟨0, by omega⟩
  let O := DGZ.signedSwap i₀ i neg
  let T : C(Space d, Space d) := ⟨O, O.continuous⟩
  have hrot : IdentDistrib
      (fun ω => (fieldPullback (rscale m) (latPt (rscale m) v)
        (F (natCutoffs m n hmn) ω)).comp T)
      (fun ω => (X ((n - m : ℕ) : ℝ≥0) ω).comp T) P P :=
    (fine_convolution_scaling h210 hmn (latPt (rscale m) v)).comp
      (ContinuousMap.continuous_precomp T).measurable
  have hsym' : IdentDistrib (fun ω => (X ((n - m : ℕ) : ℝ≥0) ω).comp T)
      (X ((n - m : ℕ) : ℝ≥0)) P P := by
    simpa only [T, ContinuousMap.comp_apply, zero_add] using
      (convolution_stationary_isometry hsym (n - m) 0 O)
  have hdist := (hrot.trans hsym').comp
    ((HigherDimLFPP.measurable_lfppDistOn_continuousMap
      (HigherDimLFPP.isOpen_cube d) ξ 0 (HigherDimLFPP.e₁ d)).const_mul (rscale m))
  convert hdist using 1
  · funext ω
    have h := lfppDistOn_sim O (latPt (rscale m) v) (rscale_pos m) ξ
      (F (natCutoffs m n hmn) ω) (obox (latPt (rscale m) v) (2 * rscale m))
      0 (HigherDimLFPP.e₁ d)
    rw [map_zero, smul_zero, add_zero,
      DGZ.latPt_add_smul_signedSwap_e₁ v i₀ i rfl neg,
      DGZ.preimage_obox_signedSwap (rscale_pos m) v i₀ i neg] at h
    exact h
  · rfl

end PositiveQMetric
