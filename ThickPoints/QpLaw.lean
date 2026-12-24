import ThickPoints.SkelRT8
import ThickPoints.OnMain
import ThickPoints.NdMain

/-!
# Step M18: the laws

* `transfer`: two centered Gaussian families with the same covariance give the same probability to an event which depends only on the set of the high points of a finite set;
* `family_isBand`: a multiple of a band along a map of points is such a family, with the covariance `κ² C_{s,t}`.
-/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Topology Set
open PositiveQMetric
open HigherDimLFPP (bandVec)

namespace ThickPoints.Qp
open RT8 (IsGaussianFamily)

variable {α : Type*} {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'}

/-- The characteristic function of a finite part of a Gaussian family. -/
theorem charFun_family [IsProbabilityMeasure P] {X : α → Ω → ℝ} {C : α → α → ℝ} (hX : IsGaussianFamily P X C) (F : Finset α) (c : α → ℝ) :
    charFun (P.map fun ω => (WithLp.toLp 2 fun i : F => X i ω : EuclideanSpace ℝ F)) (WithLp.toLp 2 fun i : F => c i) =
      charFun (gaussianReal 0 (∑ i ∈ F, ∑ j ∈ F, c i * c j * C i j).toNNReal) 1 := by
  have hm : Measurable fun ω => (WithLp.toLp 2 fun i : F => X i ω : EuclideanSpace ℝ F) := (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.2 fun i => hX.1 i)
  have hl := hX.2 F c
  rw [← hl.map_eq, charFun_apply_real, integral_map hl.aemeasurable (by fun_prop), charFun_apply, integral_map hm.aemeasurable (by fun_prop)]
  congr 1
  funext ω
  have h : inner ℝ (WithLp.toLp 2 fun i : F => X i ω : EuclideanSpace ℝ F) (WithLp.toLp 2 fun i : F => c i) = ∑ i ∈ F, c i * X i ω := by
    rw [PiLp.inner_apply, ← Finset.sum_coe_sort F]
    simp
  rw [h]; simp

/-- **Transfer.** Two centered Gaussian families with the same covariance: the set of the points of `F` with height at least `h` has the same law. -/
theorem transfer [IsProbabilityMeasure P] [IsProbabilityMeasure P'] {X : α → Ω → ℝ} {X' : α → Ω' → ℝ} {C : α → α → ℝ} (hX : IsGaussianFamily P X C) (hX' : IsGaussianFamily P' X' C)
    (F : Finset α) (h : ℝ) (Q : Set α → Prop) : P {ω | Q {x | x ∈ F ∧ h ≤ X x ω}} = P' {ω | Q {x | x ∈ F ∧ h ≤ X' x ω}} := by
  classical
  have hm : Measurable fun ω => (WithLp.toLp 2 fun i : F => X i ω : EuclideanSpace ℝ F) := (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.2 fun i => hX.1 i)
  have hm' : Measurable fun ω => (WithLp.toLp 2 fun i : F => X' i ω : EuclideanSpace ℝ F) := (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.2 fun i => hX'.1 i)
  have := (Measure.isProbabilityMeasure_map_iff hm.aemeasurable (μ := P)).2 inferInstance
  have := (Measure.isProbabilityMeasure_map_iff hm'.aemeasurable (μ := P')).2 inferInstance
  have hlaw : P.map (fun ω => (WithLp.toLp 2 fun i : F => X i ω : EuclideanSpace ℝ F)) = P'.map (fun ω => (WithLp.toLp 2 fun i : F => X' i ω : EuclideanSpace ℝ F)) := by
    refine Measure.ext_of_charFun (funext fun ξ => ?_)
    obtain ⟨c, rfl⟩ : ∃ c : α → ℝ, ξ = WithLp.toLp 2 fun i : F => c i := ⟨fun a => if ha : a ∈ F then ξ ⟨a, ha⟩ else 0, by ext i; simp⟩
    rw [charFun_family hX F c, charFun_family hX' F c]
  let A : Set (F → Prop) := {s | Q {x | ∃ hx : x ∈ F, s ⟨x, hx⟩}}
  have hA := On.measurableSet_high h A
  have h1 := congrArg (fun μ => μ {v : EuclideanSpace ℝ F | (fun x => h ≤ v x) ∈ A}) hlaw
  simp only [Measure.map_apply hm hA, Measure.map_apply hm' hA] at h1
  have e1 : ∀ {Ω₁ : Type _} (Y : α → Ω₁ → ℝ), {ω | Q {x | x ∈ F ∧ h ≤ Y x ω}} = (fun ω => (WithLp.toLp 2 fun i : F => Y i ω : EuclideanSpace ℝ F)) ⁻¹' {v : EuclideanSpace ℝ F | (fun x => h ≤ v x) ∈ A} := by
    intro Ω₁ Y; ext ω; simp only [mem_ofPred_eq, mem_preimage, A, exists_prop]
  rw [e1 X]
  refine h1.trans ?_
  congr 1; ext ω; simp only [mem_ofPred_eq, mem_preimage, A, exists_prop]

/-- A multiple of a band along a map of points is a Gaussian family. -/
theorem family_isBand {d : ℕ} {K : Space d → ℝ} {W : WhiteNoiseIndex d → Ω → ℝ} (hK : IsBandKernel K) (hW : IsWhiteNoise P W) {s t : ℝ} {H : Space d → Ω → ℝ} (hH : IsBand P W K s t H)
    (ι : α → Space d) (κ : ℝ) : IsGaussianFamily P (fun v ω => κ * H (ι v) ω) (fun v v' => κ ^ 2 * bandCov K s t (ι v) (ι v')) := by
  refine ⟨fun v => (hH.measurable _).const_mul _, fun F c => ?_⟩
  have h1 := hW.hasLaw_fintype (fun i : F => bandVec K (2 ^ (-t)) (2 ^ (-s)) (ι i)) (fun i : F => κ * c i)
  rw [← On.sum_bandCov hK s t] at h1
  have e : ∑ i : F, ∑ j : F, κ * c i * (κ * c j) * bandCov K s t (ι i) (ι j) = ∑ i ∈ F, ∑ j ∈ F, c i * c j * (κ ^ 2 * bandCov K s t (ι i) (ι j)) := by
    rw [← Finset.sum_coe_sort F]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_coe_sort F]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [e] at h1
  refine h1.congr ?_
  have hae : ∀ᵐ ω ∂P, ∀ i : F, H (ι i) ω = W (bandVec K (2 ^ (-t)) (2 ^ (-s)) (ι i)) ω := ae_all_iff.2 fun i => hH.ae_eq _
  filter_upwards [hae] with ω hω
  rw [← Finset.sum_coe_sort F]
  exact Finset.sum_congr rfl fun i _ => by rw [hω]; ring

end ThickPoints.Qp
