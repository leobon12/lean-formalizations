import AllChargeCovariance.PlaneFunctional
import AllChargeCovariance.PlaneGlueMetric

/-!
# Existence of the domain metric (every dimension)

`exists_domainMetric_of_nice`: for a rule with the three properties `NiceRule`, every locally admissible field on every open set has a domain metric in the sense of the
statement (`IsDomainMetric`), and it is a Borel function of the field. No connectedness, no finiteness, nothing on the charge.

Route: `U` is covered by countably many balls `B i` with closures `C i ⊆ W i`, the field being coupled on `W i`. The internal metrics on the `C i` are Borel functionals `M i` of the field, for
all couplings at once (`exists_functional_all`); almost surely they are compatible on the overlaps; the domain metric is the glued metric.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory TopologicalSpace Set Filter
open PositiveQMetric LQGMetric.MetricGeometry
open scoped Distributions ENNReal Topology

namespace AllChargeCovariance.Plane

attribute [local instance] cylinder

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E] [IsLocallyFiniteMeasure (volume : Measure E)]

omit [IsLocallyFiniteMeasure (volume : Measure E)] in
/-- A countable cover by balls with closure in charts. -/
theorem exists_ball_cover {U : Opens E} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → 𝓓'(U, ℝ)} (hh : IsLocallyAdmissible P h) :
    ∃ (ι : Type) (_ : Countable ι) (x : ι → E) (r : ι → ℝ) (W : ι → Opens E), (∀ i, W i ≤ U) ∧ (∀ i, Metric.closedBall (x i) (r i) ⊆ W i) ∧
      ((U : Set E) ⊆ ⋃ i, Metric.ball (x i) (r i)) ∧ ∀ i, Coupled (W i) P h := by
  have hex : ∀ x : U, ∃ (W : Opens E) (r : ℝ), W ≤ U ∧ 0 < r ∧ Metric.closedBall (x : E) r ⊆ W ∧ Coupled W P h := fun x => by
    obtain ⟨W, hxW, hWU, hc⟩ := hh.2 x x.2
    obtain ⟨r, hr, hrW⟩ := ST.exists_ball hxW
    exact ⟨W, r, hWU, hr, hrW, hc⟩
  choose W r h1 h2 h3 h4 using hex
  obtain ⟨T, hT, hTU⟩ := isOpen_iUnion_countable (fun x : U => Metric.ball (x : E) (r x)) fun x => Metric.isOpen_ball
  refine ⟨T, hT.to_subtype, fun x => x.1, fun x => r x.1, fun x => W x.1, fun x => h1 _, fun x => h3 _, fun x hx => ?_, fun x => h4 _⟩
  have h5 : x ∈ ⋃ x : U, Metric.ball (x : E) (r x) := mem_iUnion.2 ⟨⟨x, hx⟩, Metric.mem_ball_self (h2 _)⟩
  rw [← hTU] at h5
  obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 h5
  exact mem_iUnion.2 ⟨⟨y, hy⟩, hxy⟩

/-- Deterministic: the glued metric has on `W` the internal metric of a metric `D'` of the whole space, if on every `C i ∩ W` the metric `D i` has it. -/
theorem GlueData.intDist_eq {ι : Type*} {U : Set E} {B C : ι → Set E} {D : ι → ExtMetric E} (H : GlueData U B C D) {W : Set E} (hWU : W ⊆ U)
    {D' : ExtMetric E} (hD' : Continuous D'.val) (h : ∀ i, ∀ S ⊆ C i ∩ W, ∀ x y, intDist (D i) S x y = intDist D' S x y) (x y : U) :
    intDist H.glueMet {z : U | (z : E) ∈ W} x y = intDist D' W x y := by
  have hloc : ∀ i, ∀ x y : U, intDist H.glueMet {z : U | (z : E) ∈ W ∩ B i} x y = intDist D' (W ∩ B i) x y := fun i x y => by
    rw [H.intDist_glueMet i inter_subset_right, h i _ fun z hz => ⟨H.sub i hz.2, hz.1⟩]
  apply le_antisymm
  · have hE : Tri (extOn fun p : U × U => intDist H.glueMet {z : U | (z : E) ∈ W} p.1 p.2) := extOn_tri fun a b c => intDist_tri _ _ a b c
    have h1 := le_intDist_of_cover (D := D') (curvesCont_of_continuous hD' W) H.isOpen (hWU.trans H.cover) hE (fun i a ha b hb => ?_) x y
    · rwa [extOn_of_mem _ x.2 y.2] at h1
    · rw [extOn_of_mem _ (hWU ha.1) (hWU hb.1)]
      refine le_trans ?_ (hloc i ⟨a, hWU ha.1⟩ ⟨b, hWU hb.1⟩).le
      exact intDist_anti _ (fun z hz => hz.1) _ _
  · have hE : Tri fun a b : U => intDist D' W a b := fun a b c => intDist_tri _ _ _ _ _
    refine le_intDist_of_cover (D := H.glueMet) (curvesCont_of_continuous H.continuous_val_glueMet _) (T := fun i => {z : U | (z : E) ∈ B i})
      (fun i => (H.isOpen i).preimage continuous_subtype_val) (fun z _ => ?_) hE (fun i a _ b _ => ?_) x y
    · obtain ⟨i, hi⟩ := mem_iUnion.1 (H.cover z.2)
      exact mem_iUnion.2 ⟨i, hi⟩
    · exact (intDist_anti D' inter_subset_left _ _).trans (hloc i a b).ge

/-- The metric with all distances infinite, used off the good event. -/
def topMet (α : Type*) : ExtMetric α := by
  classical
  exact ⟨fun p => if p.1 = p.2 then 0 else ∞, fun x => by simp, fun x y h => by by_contra hne; simp [hne] at h, fun x y => by simp [eq_comm],
    fun x y z => by by_cases h1 : x = y <;> by_cases h2 : y = z <;> simp_all⟩

variable (SB : ∀ U : Opens E, StandardBorelSpace 𝓓'(U, ℝ))
include SB

/-- **Existence of the domain metric.** -/
theorem exists_domainMetric_of_nice {D : 𝓓'((⊤ : Opens E), ℝ) → LSCMetric E} (hD : NiceRule D) {U : Opens E} {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (h : Ω → 𝓓'(U, ℝ)) (hh : IsLocallyAdmissible P h) :
    ∃ (d : Ω → ExtMetric U) (F : 𝓓'(U, ℝ) → (U × U → ℝ≥0∞)), IsDomainMetric D P h d ∧ Measurable F ∧ ∀ᵐ ω ∂P, ∀ p : U × U, d ω p = F (h ω) p := by
  classical
  have := FiniteDimensional.proper ℝ E
  have hsU := SB U
  have hm : Measurable h := hh.1
  obtain ⟨ι, hι, c, r, W, hWU, hCW, hcov, hcoup⟩ := exists_ball_cover hh
  let C : ι → Set E := fun i => Metric.closedBall (c i) (r i)
  let B : ι → Set E := fun i => Metric.ball (c i) (r i)
  have hCc : ∀ i, IsCompact (C i) := fun i => isCompact_closedBall _ _
  choose M hM hMe using fun i => exists_functional_all SB hD (hCc i) (hCW i) hm (hcoup i)
  -- the functionals are internal metrics
  have hA : ∀ i, ∀ᵐ ω ∂P, ∃ D' : LSCMetric E, Continuous D'.toExtMetric.val ∧ ∀ x y, M i (h ω) (x, y) = intDist D'.toExtMetric (C i) x y := by
    intro i
    obtain ⟨Ω₁, _, P₁, hP₁, π₁, g₁, hd₁, hg₁, he₁⟩ := Coupled.copy SB hm hm rfl (hcoup i)
    refine hd₁.2 _ ?_
    filter_upwards [hMe i Ω₁ P₁ π₁ g₁ hd₁.1 hg₁ he₁, hD.cont P₁ g₁ hg₁] with ω h1 h2
    exact ⟨D (g₁ ω), h2, fun x y => h1 (x, y)⟩
  -- they are compatible with each other and with every coupling
  have hK : ∀ i, ∀ (W' : Opens E) (Ω' : Type) [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P'] (π : Ω' → Ω) (g : Ω' → 𝓓'((⊤ : Opens E), ℝ)),
      W' ≤ U → MeasurePreserving π P' P → IsAdmissible g P' → (∀ᵐ ω' ∂P', restr W' (h (π ω')) = restr W' (g ω')) →
      ∀ᵐ ω' ∂P', ∀ D' : LSCMetric E, (∀ x y, M i (h (π ω')) (x, y) = intDist D'.toExtMetric (C i) x y) →
        ∀ S ⊆ C i ∩ W', ∀ x y, intDist D'.toExtMetric S x y = intDist (D (g ω')).toExtMetric S x y := by
    intro i W' Ω' _ P' _ π g hWU' hπ hg he
    obtain ⟨Ω₂, _, P₂, hP₂, π₂, g₂, hd₂, hg₂, he₂⟩ := Coupled.copy_ext SB hm (hcoup i) hπ
    refine hd₂.2 (fun ω' => ∀ D' : LSCMetric E, (∀ x y, M i (h (π ω')) (x, y) = intDist D'.toExtMetric (C i) x y) →
        ∀ S ⊆ C i ∩ W', ∀ x y, intDist D'.toExtMetric S x y = intDist (D (g ω')).toExtMetric S x y) ?_
    filter_upwards [hMe i Ω₂ P₂ (π ∘ π₂) g₂ (hπ.comp hd₂.1) hg₂ he₂,
      hD.loc' P₂ g₂ (fun ω => g (π₂ ω)) hg₂ (ST.IsAdmissible.comp hd₂.1 hg) (W i ⊓ W') (by
        filter_upwards [he₂, hd₂.1.quasiMeasurePreserving.ae he] with ω h1 h2
        rw [← ST.restr_restr (inf_le_left : W i ⊓ W' ≤ W i) le_top (g₂ ω), ← h1, ← ST.restr_restr (inf_le_right : W i ⊓ W' ≤ W') le_top (g (π₂ ω)), ← h2,
          ST.restr_restr inf_le_left (hWU i), ST.restr_restr inf_le_right hWU'])] with ω h1 h2 D' hD' S hS x y
    rw [← h2 S (fun z hz => ⟨hCW i (hS hz).1, (hS hz).2⟩)]
    refine intDist_congr_subset (S := C i) (fun z hz => (hS hz).1) (fun a _ b _ => ?_) x y
    rw [← hD']
    exact h1 (a, b)
  have hcomp : ∀ i j, ∀ᵐ ω ∂P, ∀ D₁ D₂ : LSCMetric E, (∀ x y, M i (h ω) (x, y) = intDist D₁.toExtMetric (C i) x y) →
      (∀ x y, M j (h ω) (x, y) = intDist D₂.toExtMetric (C j) x y) → ∀ x y, intDist D₁.toExtMetric (C i ∩ C j) x y = intDist D₂.toExtMetric (C i ∩ C j) x y := by
    intro i j
    obtain ⟨Ω₁, _, P₁, hP₁, π₁, g₁, hd₁, hg₁, he₁⟩ := Coupled.copy SB hm hm rfl (hcoup j)
    refine hd₁.2 _ ?_
    filter_upwards [hK i (W j) Ω₁ P₁ π₁ g₁ (hWU j) hd₁.1 hg₁ he₁, hMe j Ω₁ P₁ π₁ g₁ hd₁.1 hg₁ he₁] with ω h1 h2 D₁ D₂ e1 e2 x y
    rw [h1 D₁ e1 (C i ∩ C j) (fun z hz => ⟨hz.1, hCW j hz.2⟩) x y]
    refine intDist_congr_subset (S := C j) inter_subset_right (fun a _ b _ => ?_) x y
    rw [← e2]
    exact (h2 (a, b)).symm
  -- the good event
  let Good : Ω → Prop := fun ω => ∃ D' : ι → LSCMetric E, (∀ i x y, M i (h ω) (x, y) = intDist (D' i).toExtMetric (C i) x y) ∧
    GlueData (U : Set E) B C fun i => (D' i).toExtMetric
  have hgood : ∀ᵐ ω ∂P, Good ω := by
    filter_upwards [ae_all_iff.2 hA, ae_all_iff.2 fun i => ae_all_iff.2 (hcomp i)] with ω h1 h2
    choose D' h3 h4 using h1
    exact ⟨D', h4, fun i => Metric.isOpen_ball, fun i => Metric.ball_subset_closedBall, fun i => (hCW i).trans (hWU i), hcov, h3, fun i j => h2 i j _ _ (h4 i) (h4 j)⟩
  let d : Ω → ExtMetric U := fun ω => if hω : Good ω then hω.choose_spec.2.glueMet else topMet U
  have hd : ∀ ω, Good ω → ∃ (D' : ι → LSCMetric E) (H : GlueData (U : Set E) B C fun i => (D' i).toExtMetric),
      (∀ i x y, M i (h ω) (x, y) = intDist (D' i).toExtMetric (C i) x y) ∧ d ω = H.glueMet := fun ω hω =>
    ⟨hω.choose, hω.choose_spec.2, hω.choose_spec.1, dite_eq_left hω⟩
  -- the Borel functional
  obtain ⟨F, hF, hFe⟩ := exists_version_glue (P := P) hm hCc (m := fun ω i x y => M i (h ω) (x, y)) (by
    filter_upwards [hgood] with ω hω i
    obtain ⟨D', H, h1, -⟩ := hd ω hω
    refine ⟨?_, fun x y hxy => ?_⟩
    · have h2 := lsc_intDist (D' i) (hCc i)
      simpa only [h1] using h2
    · change M i (h ω) (x, y) ≠ ∞ at hxy
      rw [h1] at hxy
      exact (mem_of_intDist_ne_top _ hxy).1) (fun i => ⟨M i, hM i, Eventually.of_forall fun ω p => rfl⟩)
  refine ⟨d, fun k p => F k (p.1, p.2), ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · filter_upwards [hgood] with ω hω
    obtain ⟨D', H, -, h2⟩ := hd ω hω
    rw [h2]; exact H.isLength_glueMet
  · filter_upwards [hgood] with ω hω γ a b hγ _
    obtain ⟨D', H, -, h2⟩ := hd ω hω
    rw [h2] at hγ
    exact H.continuous_val_glueMet.comp_continuousOn hγ.2
  · intro W' hWU' Ω' _ P' π g hπ hg he
    have hP' := isProb_of_mp hπ
    filter_upwards [hπ.quasiMeasurePreserving.ae hgood, ae_all_iff.2 fun i => hK i W' Ω' P' π g hWU' hπ hg he, hD.cont P' g hg] with ω h1 h2 h3 x y _ _
    obtain ⟨D', H, h4, h5⟩ := hd _ h1
    rw [h5]
    exact H.intDist_eq hWU' h3 (fun i S hS => h2 i (D' i) (h4 i) S hS) x y
  · exact measurable_pi_iff.2 fun p => hF.comp (measurable_id.prodMk measurable_const)
  · filter_upwards [hgood, hFe] with ω h1 h2 p
    obtain ⟨D', H, h4, h5⟩ := hd _ h1
    rw [h5, h2, H.glueMet_apply]
    congr 1
    funext i x y
    exact (h4 i x y).symm

end AllChargeCovariance.Plane
