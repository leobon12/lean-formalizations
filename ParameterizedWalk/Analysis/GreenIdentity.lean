import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import BouRabeeGwynne.CoordinateLaplacian

/-!
# Green's identities on `ℝ^d` against compactly supported test functions

For an open set `W`, `g ∈ C²` with compact support in `W`:
* `∫ f Δg = -∫ ⟨∇f, ∇g⟩` for `f ∈ C¹(W)` (`integral_mul_laplacian_eq_neg_integral_inner`);
* `∫ f Δg = ∫ Δf g` for `f ∈ C²(W)` (`integral_mul_laplacian_eq_integral_laplacian_mul`).

These are the integrations by parts behind every weak formulation of the appendix (Paper §9;
blueprint Convention 9.0(f)): they convert the gradient form of `IsWeakSolution` into the distributional
form `∫ u (-Δφ)`, and back.  The proof cuts `f` off near `tsupport g` (`exists_cutoff_eq_one`) and
integrates by parts coordinatewise (Mathlib's `integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable`),
using BRG's coordinate expression of the Laplacian `laplacian_eq_sum_coordinate_second`.
-/

open MeasureTheory Metric Filter Set Function
open scoped InnerProductSpace Topology ContDiff
open InnerProductSpace Laplacian

namespace ParameterizedWalk

open BouRabeeGwynne

variable {d : ℕ}

/-- A smooth cutoff: `χ = 1` on an open neighbourhood of the compact set `K`, with compact support
inside the open set `W ⊇ K`. -/
theorem exists_cutoff_eq_one {K W : Set (Euc d)} (hK : IsCompact K) (hW : IsOpen W) (hKW : K ⊆ W) :
    ∃ (χ : Euc d → ℝ) (V : Set (Euc d)), ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ W ∧
      IsOpen V ∧ K ⊆ V ∧ EqOn χ 1 V := by
  obtain ⟨L, hL, hKL, hLW⟩ := exists_compact_between hK hW hKW
  obtain ⟨O, hO, hLO, hOW, hOc⟩ := exists_open_between_and_isCompact_closure hL hW hLW
  obtain ⟨χ, hχ, _, hχsupp, hχone⟩ := exists_contDiff_support_eq_eq_one_iff (n := ⊤) hO hL.isClosed hLO
  refine ⟨χ, interior L, hχ, ?_, ?_, isOpen_interior, hKL, ?_⟩
  · simpa only [HasCompactSupport, tsupport, hχsupp] using hOc
  · simpa only [tsupport, hχsupp] using hOW
  · intro x hx
    exact (hχone x).1 (interior_subset hx)

/-- Cut a `C^n` function on `W` off near a compact `K ⊆ W`: the result is globally `C^n`, compactly
supported in `W`, and equal to the function on an open neighbourhood of `K`. -/
theorem exists_contDiff_compactSupport_eq_on_nhds {n : ℕ∞} {K W : Set (Euc d)} (hK : IsCompact K)
    (hW : IsOpen W) (hKW : K ⊆ W) {f : Euc d → ℝ} (hf : ContDiffOn ℝ n f W) :
    ∃ (g : Euc d → ℝ) (V : Set (Euc d)), ContDiff ℝ n g ∧ HasCompactSupport g ∧ tsupport g ⊆ W ∧
      IsOpen V ∧ K ⊆ V ∧ EqOn g f V := by
  obtain ⟨χ, V, hχ, hχc, hχW, hV, hKV, hχ1⟩ := exists_cutoff_eq_one hK hW hKW
  refine ⟨fun x => χ x * f x, V, ?_, hχc.mul_right, (tsupport_mul_subset_left).trans hχW, hV, hKV, ?_⟩
  · refine contDiff_iff_contDiffAt.2 fun x => ?_
    by_cases hx : x ∈ W
    · exact (hχ.of_le (by exact_mod_cast le_top)).contDiffAt.mul (hf.contDiffAt (hW.mem_nhds hx))
    · have hxs : x ∉ tsupport χ := fun h => hx (hχW h)
      have hzero : (fun y => χ y * f y) =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
        filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hxs] with y hy
        rw [image_eq_zero_of_notMem_tsupport hy, zero_mul]
      exact contDiffAt_const.congr_of_eventuallyEq hzero
  · intro x hx
    simp [hχ1 hx]

/-- The Laplacian of a function vanishes off its topological support. -/
theorem laplacian_eq_zero_of_notMem_tsupport {g : Euc d → ℝ} {x : Euc d} (hx : x ∉ tsupport g) :
    Δ g x = 0 := by
  have h : g =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
    filter_upwards [(isClosed_tsupport g).isOpen_compl.mem_nhds hx] with y hy
    exact image_eq_zero_of_notMem_tsupport hy
  rw [(laplacian_congr_nhds h).eq_of_nhds]
  simp [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]

theorem gradient_eq_zero_of_notMem_tsupport {g : Euc d → ℝ} {x : Euc d} (hx : x ∉ tsupport g) :
    gradient g x = 0 := by
  have h : g =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
    filter_upwards [(isClosed_tsupport g).isOpen_compl.mem_nhds hx] with y hy
    exact image_eq_zero_of_notMem_tsupport hy
  rw [gradient, h.fderiv_eq]
  simp

/-- The inner product of two gradients in coordinates. -/
theorem inner_gradient_eq_sum (f g : Euc d → ℝ) (x : Euc d) :
    ⟪gradient f x, gradient g x⟫_ℝ = ∑ i : Fin d,
      fderiv ℝ f x (EuclideanSpace.basisFun (Fin d) ℝ i) *
        fderiv ℝ g x (EuclideanSpace.basisFun (Fin d) ℝ i) := by
  rw [← (EuclideanSpace.basisFun (Fin d) ℝ).sum_inner_mul_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [real_inner_comm (gradient g x)]
  simp only [gradient, toDual_symm_apply]

/-- Integration by parts, the global compactly supported case: `f ∈ C¹` with compact support,
`g ∈ C²`. -/
theorem integral_mul_laplacian_eq_neg_integral_inner_of_compactSupport {f g : Euc d → ℝ}
    (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f) (hg : ContDiff ℝ 2 g) :
    ∫ x, f x * Δ g x = -∫ x, ⟪gradient f x, gradient g x⟫_ℝ := by
  set e := EuclideanSpace.basisFun (Fin d) ℝ
  have hΔ : ∀ x, Δ g x = ∑ i : Fin d, fderiv ℝ (fun y => fderiv ℝ g y (e i)) x (e i) := fun x =>
    laplacian_eq_sum_coordinate_second isOpen_univ hg.contDiffOn (mem_univ x)
  have hgi : ∀ i : Fin d, ContDiff ℝ 1 (fun y => fderiv ℝ g y (e i)) := fun i =>
    (hg.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  have hfd : Continuous (fderiv ℝ f) := hf.continuous_fderiv one_ne_zero
  have hterm : ∀ i : Fin d, ∫ x, f x * fderiv ℝ (fun y => fderiv ℝ g y (e i)) x (e i) =
      -∫ x, fderiv ℝ f x (e i) * fderiv ℝ g x (e i) := by
    intro i
    refine integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable ?_ ?_ ?_ ?_ ?_
    · exact ((hfd.clm_apply continuous_const).mul (hgi i).continuous).integrable_of_hasCompactSupport
        ((hfc.fderiv_apply (𝕜 := ℝ) (e i)).mul_right)
    · exact (hf.continuous.mul (((hgi i).continuous_fderiv one_ne_zero).clm_apply
        continuous_const)).integrable_of_hasCompactSupport hfc.mul_right
    · exact (hf.continuous.mul (hgi i).continuous).integrable_of_hasCompactSupport hfc.mul_right
    · exact fun x _ => (hf.differentiable one_ne_zero).differentiableAt
    · exact fun x _ => ((hgi i).differentiable one_ne_zero).differentiableAt
  have hint : ∀ i ∈ (Finset.univ : Finset (Fin d)),
      Integrable (fun x => f x * fderiv ℝ (fun y => fderiv ℝ g y (e i)) x (e i)) := by
    intro i _
    exact (hf.continuous.mul (((hgi i).continuous_fderiv one_ne_zero).clm_apply
      continuous_const)).integrable_of_hasCompactSupport hfc.mul_right
  have hint' : ∀ i ∈ (Finset.univ : Finset (Fin d)),
      Integrable (fun x => fderiv ℝ f x (e i) * fderiv ℝ g x (e i)) := by
    intro i _
    exact ((hfd.clm_apply continuous_const).mul (hgi i).continuous).integrable_of_hasCompactSupport
      ((hfc.fderiv_apply (𝕜 := ℝ) (e i)).mul_right)
  calc ∫ x, f x * Δ g x
      = ∫ x, ∑ i : Fin d, f x * fderiv ℝ (fun y => fderiv ℝ g y (e i)) x (e i) := by
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        simp only [hΔ x, Finset.mul_sum]
    _ = ∑ i : Fin d, ∫ x, f x * fderiv ℝ (fun y => fderiv ℝ g y (e i)) x (e i) :=
        integral_finsetSum _ hint
    _ = ∑ i : Fin d, -∫ x, fderiv ℝ f x (e i) * fderiv ℝ g x (e i) :=
        Finset.sum_congr rfl fun i _ => hterm i
    _ = -∫ x, ⟪gradient f x, gradient g x⟫_ℝ := by
        rw [Finset.sum_neg_distrib, ← integral_finsetSum _ hint']
        congr 1
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        simp only [inner_gradient_eq_sum f g x]
        rfl

/-- **Green's first identity against test functions.** For `f ∈ C¹(W)` and `g ∈ C²` with compact
support in the open set `W`: `∫ f Δg = -∫ ⟨∇f, ∇g⟩`. -/
theorem integral_mul_laplacian_eq_neg_integral_inner {W : Set (Euc d)} (hW : IsOpen W)
    {f g : Euc d → ℝ} (hf : ContDiffOn ℝ 1 f W) (hg : ContDiff ℝ 2 g) (hgc : HasCompactSupport g)
    (hgW : tsupport g ⊆ W) :
    ∫ x, f x * Δ g x = -∫ x, ⟪gradient f x, gradient g x⟫_ℝ := by
  obtain ⟨F, V, hF, hFc, -, hV, hgV, hFf⟩ :=
    exists_contDiff_compactSupport_eq_on_nhds (n := 1) hgc hW hgW hf
  have h1 : ∫ x, f x * Δ g x = ∫ x, F x * Δ g x := by
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ tsupport g
    · simp [hFf (hgV hx)]
    · simp [laplacian_eq_zero_of_notMem_tsupport hx]
  have h2 : ∫ x, ⟪gradient f x, gradient g x⟫_ℝ = ∫ x, ⟪gradient F x, gradient g x⟫_ℝ := by
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ tsupport g
    · have : F =ᶠ[𝓝 x] f := by
        filter_upwards [hV.mem_nhds (hgV hx)] with y hy
        exact hFf hy
      simp only [gradient, this.fderiv_eq]
    · simp [gradient_eq_zero_of_notMem_tsupport hx]
  rw [h1, h2]
  exact integral_mul_laplacian_eq_neg_integral_inner_of_compactSupport hF hFc hg

/-- **Green's second identity against test functions.** For `f ∈ C²(W)` and `g ∈ C²` with compact
support in the open set `W`: `∫ f Δg = ∫ Δf g`. -/
theorem integral_mul_laplacian_eq_integral_laplacian_mul {W : Set (Euc d)} (hW : IsOpen W)
    {f g : Euc d → ℝ} (hf : ContDiffOn ℝ 2 f W) (hg : ContDiff ℝ 2 g) (hgc : HasCompactSupport g)
    (hgW : tsupport g ⊆ W) :
    ∫ x, f x * Δ g x = ∫ x, Δ f x * g x := by
  obtain ⟨F, V, hF, hFc, -, hV, hgV, hFf⟩ :=
    exists_contDiff_compactSupport_eq_on_nhds (n := 2) hgc hW hgW hf
  have hΔF : ∀ x ∈ V, Δ F x = Δ f x := fun x hx =>
    (laplacian_congr_nhds (by filter_upwards [hV.mem_nhds hx] with y hy using hFf hy)).eq_of_nhds
  have h1 : ∫ x, f x * Δ g x = ∫ x, F x * Δ g x := by
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ tsupport g
    · simp [hFf (hgV hx)]
    · simp [laplacian_eq_zero_of_notMem_tsupport hx]
  have h2 : ∫ x, Δ f x * g x = ∫ x, Δ F x * g x := by
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ tsupport g
    · simp [hΔF x (hgV hx)]
    · simp [image_eq_zero_of_notMem_tsupport hx]
  rw [h1, h2, integral_mul_laplacian_eq_neg_integral_inner_of_compactSupport
      (hF.of_le (by norm_num)) hFc hg]
  have h3 := integral_mul_laplacian_eq_neg_integral_inner_of_compactSupport
    (hg.of_le (by norm_num)) hgc hF
  have h4 : ∫ x, Δ F x * g x = ∫ x, g x * Δ F x := by simp_rw [mul_comm]
  rw [h4, h3]
  simp_rw [real_inner_comm]

/-- The Laplacian of a `C²` function is continuous. -/
theorem continuous_laplacian {φ : Euc d → ℝ} (hφ : ContDiff ℝ 2 φ) : Continuous (Δ φ) := by
  have h : Δ φ = fun x => ∑ i : Fin d, fderiv ℝ (fun y => fderiv ℝ φ y
      (EuclideanSpace.basisFun (Fin d) ℝ i)) x (EuclideanSpace.basisFun (Fin d) ℝ i) :=
    funext fun x => laplacian_eq_sum_coordinate_second isOpen_univ hφ.contDiffOn (mem_univ x)
  rw [h]
  refine continuous_finsetSum _ fun i _ => ?_
  exact ((((hφ.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const).continuous_fderiv
    one_ne_zero).clm_apply continuous_const)

/-- The Laplacian of a compactly supported function is compactly supported. -/
theorem hasCompactSupport_laplacian {φ : Euc d → ℝ} (hφ : HasCompactSupport φ) :
    HasCompactSupport (Δ φ) :=
  hφ.mono' fun x hx => by
    by_contra h
    exact hx (laplacian_eq_zero_of_notMem_tsupport h)

theorem tsupport_laplacian_subset (φ : Euc d → ℝ) : tsupport (Δ φ) ⊆ tsupport φ :=
  closure_minimal (fun x hx => by
    by_contra h
    exact hx (laplacian_eq_zero_of_notMem_tsupport h)) (isClosed_tsupport φ)

end ParameterizedWalk
