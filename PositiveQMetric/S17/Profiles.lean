import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Analysis.Normed.Module.FiniteDimension
import HigherDimLFPP.Frozen.Rd

/-!
# Countable smooth signed profiles

SV-17.18; Lemma 13.26, paper p. 75, text lines 3990–4006. A countable dense
family on each bounded support class, followed by countably many smooth scalar
thresholds, gives the support-sensitive approximation asserted there. The scalar
threshold removes all values small enough for uniform approximation to create a
wrong sign. This uses the existing compact-open topology and smooth transition
calculus instead of introducing a separate bump or convolution theory.
-/

set_option autoImplicit false
noncomputable section
open Set Topology Metric
open HigherDimLFPP (Rd)

namespace PositiveQMetric

/-- Smoothly remove values of magnitude at most `δ`, leaving values of magnitude
at least `2δ` unchanged. The parameter is positive in all applications. -/
def signedProfileCut (δ u : ℝ) : ℝ :=
  u * Real.smoothTransition ((u ^ 2 - δ ^ 2) / (3 * δ ^ 2))

lemma signedProfileCut_zero {δ u : ℝ} (hδ : 0 < δ) (hu : |u| ≤ δ) :
    signedProfileCut δ u = 0 := by
  have hsq : u ^ 2 ≤ δ ^ 2 := by
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg u) hδ.le).mpr hu
  rw [signedProfileCut, Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hsq) (by positivity)), mul_zero]

lemma signedProfileCut_eq_self {δ u : ℝ} (hδ : 0 < δ) (hu : 2 * δ ≤ |u|) :
    signedProfileCut δ u = u := by
  have hsq : (2 * δ) ^ 2 ≤ u ^ 2 := by
    simpa only [sq_abs] using
      (sq_le_sq₀ (by positivity : 0 ≤ 2 * δ) (abs_nonneg u)).mpr hu
  have hden : 0 < 3 * δ ^ 2 := by positivity
  rw [signedProfileCut, Real.smoothTransition.one_of_one_le
    ((le_div_iff₀ hden).mpr (by nlinarith)), mul_one]

lemma signedProfileCut_error {δ : ℝ} (hδ : 0 < δ) (u : ℝ) :
    |signedProfileCut δ u - u| ≤ 2 * δ := by
  by_cases hu : 2 * δ ≤ |u|
  · rw [signedProfileCut_eq_self hδ hu, sub_self, abs_zero]
    positivity
  · have hu' : |u| ≤ 2 * δ := le_of_lt (lt_of_not_ge hu)
    have hθ₀ := Real.smoothTransition.nonneg ((u ^ 2 - δ ^ 2) / (3 * δ ^ 2))
    have hθ₁ := Real.smoothTransition.le_one ((u ^ 2 - δ ^ 2) / (3 * δ ^ 2))
    have hθ : |Real.smoothTransition ((u ^ 2 - δ ^ 2) / (3 * δ ^ 2)) - 1| ≤ 1 :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    calc |signedProfileCut δ u - u| =
        |u| * |Real.smoothTransition ((u ^ 2 - δ ^ 2) / (3 * δ ^ 2)) - 1| := by
          rw [signedProfileCut, ← abs_mul]
          congr 1
          ring
      _ ≤ |u| * 1 := mul_le_mul_of_nonneg_left hθ (abs_nonneg u)
      _ ≤ 2 * δ := by simpa using hu'

lemma signedProfileCut_pos_imp {δ u v : ℝ} (hδ : 0 < δ) (huv : |u - v| < δ)
    (hu : 0 < signedProfileCut δ u) : 0 < v := by
  have hθ := Real.smoothTransition.nonneg ((u ^ 2 - δ ^ 2) / (3 * δ ^ 2))
  have hu₀ : 0 < u := by
    by_contra h
    have := mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt h) hθ
    exact (not_le_of_gt hu) this
  have hlarge : δ < |u| := by
    by_contra h
    have := signedProfileCut_zero hδ (le_of_not_gt h)
    linarith
  rw [abs_of_pos hu₀] at hlarge
  have := (abs_lt.mp huv).2
  linarith

lemma signedProfileCut_neg_imp {δ u v : ℝ} (hδ : 0 < δ) (huv : |u - v| < δ)
    (hu : signedProfileCut δ u < 0) : v < 0 := by
  have hθ := Real.smoothTransition.nonneg ((u ^ 2 - δ ^ 2) / (3 * δ ^ 2))
  have hu₀ : u < 0 := by
    by_contra h
    have := mul_nonneg (le_of_not_gt h) hθ
    exact (not_le_of_gt hu) this
  have hlarge : δ < |u| := by
    by_contra h
    have := signedProfileCut_zero hδ (le_of_not_gt h)
    linarith
  rw [abs_of_neg hu₀] at hlarge
  have := (abs_lt.mp huv).1
  linarith

lemma contDiff_signedProfileCut (δ : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (signedProfileCut δ) := by
  unfold signedProfileCut
  exact contDiff_id.mul (Real.smoothTransition.contDiff.comp
    (((contDiff_id.pow 2).sub contDiff_const).div_const _))

/-- The literal smooth compact-support condition on the prescribed open region.
No metric data or certificate enters this predicate. -/
def SmoothCompactlySupportedIn {d : ℕ} (O : Set (Rd d)) (f : Rd d → ℝ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) f ∧ HasCompactSupport f ∧ tsupport f ⊆ O

lemma SmoothCompactlySupportedIn.signedProfileCut {d : ℕ} {O : Set (Rd d)}
    {f : Rd d → ℝ} (hf : SmoothCompactlySupportedIn O f) (δ : ℝ) :
    SmoothCompactlySupportedIn O (fun x => signedProfileCut δ (f x)) := by
  refine ⟨(contDiff_signedProfileCut δ).comp hf.1, ?_, ?_⟩
  · exact hf.2.1.mul_right
  · exact tsupport_mul_subset_left.trans hf.2.2

/-- A countable family of smooth functions in `O` is dense in the uniform norm
on the whole space. Bounded support classes make compact-open density global. -/
theorem exists_countableSmoothProfiles {d : ℕ} (O : Set (Rd d)) :
    ∃ F : Set C(Rd d, ℝ), F.Countable ∧
      (∀ g ∈ F, SmoothCompactlySupportedIn O g) ∧
      ∀ f : Rd d → ℝ, SmoothCompactlySupportedIn O f → ∀ ε > 0,
        ∃ g ∈ F, ∀ x, |g x - f x| < ε := by
  classical
  let B (n : ℕ) : Set C(Rd d, ℝ) :=
    {g | SmoothCompactlySupportedIn O g ∧ tsupport g ⊆ closedBall 0 (n : ℝ)}
  choose T hTc hTs hTd using
    (fun n : ℕ => TopologicalSpace.exists_countable_dense_subset (B n))
  let F : Set C(Rd d, ℝ) := ⋃ n, T n
  refine ⟨F, countable_iUnion hTc, ?_, ?_⟩
  · intro g hg
    obtain ⟨n, hgn⟩ := mem_iUnion.mp hg
    exact (hTs n hgn).1
  · intro f hf ε hε
    let fc : C(Rd d, ℝ) := ⟨f, hf.1.continuous⟩
    obtain ⟨R, hR⟩ := hf.2.1.isCompact.isBounded.subset_closedBall (0 : Rd d)
    obtain ⟨n, hn⟩ := exists_nat_gt R
    have hfn : fc ∈ B n := ⟨hf, hR.trans (closedBall_subset_closedBall hn.le)⟩
    let K : Set (Rd d) := closedBall 0 (n : ℝ)
    have hK : IsCompact K := isCompact_closedBall _ _
    have : CompactSpace K := isCompact_iff_compactSpace.mp hK
    let N : Set C(Rd d, ℝ) :=
      (fun g : C(Rd d, ℝ) => g.restrict K) ⁻¹' ball (fc.restrict K) ε
    have hNo : IsOpen N := isOpen_ball.preimage (ContinuousMap.continuous_restrict K)
    have hfN : fc ∈ N := mem_ball_self hε
    obtain ⟨g, hgN, hgT⟩ := mem_closure_iff.mp (hTd n hfn) N hNo hfN
    refine ⟨g, mem_iUnion.mpr ⟨n, hgT⟩, fun x => ?_⟩
    by_cases hx : x ∈ K
    · have hdist : dist (g.restrict K) (fc.restrict K) < ε := hgN
      have hpoint := (ContinuousMap.dist_apply_le_dist (f := g.restrict K)
        (g := fc.restrict K) ⟨x, hx⟩).trans_lt hdist
      simpa [ContinuousMap.restrict_apply, Real.dist_eq, fc] using hpoint
    · have hfx : f x = 0 := image_eq_zero_of_notMem_tsupport
        (fun h => hx (hfn.2 h))
      have hgx : g x = 0 := image_eq_zero_of_notMem_tsupport
        (fun h => hx ((hTs n hgT).2 h))
      simpa only [hfx, hgx, sub_self, abs_zero] using hε

/-- SV-17.18 / Lemma 13.26: one countable family, independent of the target
function and error tolerance, approximates every compact smooth profile while
preserving both open sign regions exactly. The prescribed region may be any
set; in particular it may be the rational open collector/data region. -/
theorem exists_countableSignedProfiles {d : ℕ} (O : Set (Rd d)) :
    ∃ F : Set (Rd d → ℝ), F.Countable ∧
      (∀ g ∈ F, SmoothCompactlySupportedIn O g) ∧
      ∀ f, SmoothCompactlySupportedIn O f → ∀ t > 0,
        ∃ g ∈ F, (∀ x, |g x - f x| < t) ∧
          {x | 0 < g x} ⊆ {x | 0 < f x} ∧
          {x | g x < 0} ⊆ {x | f x < 0} := by
  classical
  obtain ⟨G, hGc, hGs, hGd⟩ := exists_countableSmoothProfiles O
  let δ (n : ℕ) : ℝ := 1 / (n + 1 : ℝ)
  have hδ (n : ℕ) : 0 < δ n := by dsimp [δ]; positivity
  let F : Set (Rd d → ℝ) :=
    ⋃ n : ℕ, (fun g : C(Rd d, ℝ) => fun x => signedProfileCut (δ n) (g x)) '' G
  refine ⟨F, countable_iUnion (fun n => hGc.image _), ?_, ?_⟩
  · intro g hg
    obtain ⟨n, hn⟩ := mem_iUnion.mp hg
    obtain ⟨g₀, hgG, rfl⟩ := hn
    exact (hGs g₀ hgG).signedProfileCut _
  · intro f hf t ht
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (by linarith : 0 < t / 4)
    have hn' : δ n < t / 4 := hn
    obtain ⟨g, hg, hgf⟩ := hGd f hf (δ n) (hδ n)
    refine ⟨fun x => signedProfileCut (δ n) (g x),
      mem_iUnion.mpr ⟨n, ⟨g, hg, rfl⟩⟩, ?_, ?_, ?_⟩
    · intro x
      calc |signedProfileCut (δ n) (g x) - f x| ≤
          |signedProfileCut (δ n) (g x) - g x| + |g x - f x| := abs_sub_le _ _ _
        _ < 2 * δ n + δ n := add_lt_add_of_le_of_lt
          (signedProfileCut_error (hδ n) (g x)) (hgf x)
        _ < t := by linarith
    · intro x hx
      exact signedProfileCut_pos_imp (hδ n) (hgf x) hx
    · intro x hx
      exact signedProfileCut_neg_imp (hδ n) (hgf x) hx

/-- The approximation has a strict common uniform margin, hence its uniform
supremum error is strictly below the prescribed tolerance. -/
theorem exists_countableSignedProfiles_with_margin {d : ℕ} (O : Set (Rd d)) :
    ∃ F : Set (Rd d → ℝ), F.Countable ∧
      (∀ g ∈ F, SmoothCompactlySupportedIn O g) ∧
      ∀ f, SmoothCompactlySupportedIn O f → ∀ t > 0,
        ∃ g ∈ F, (∃ r, 0 ≤ r ∧ r < t ∧ ∀ x, |g x - f x| ≤ r) ∧
          {x | 0 < g x} ⊆ {x | 0 < f x} ∧
          {x | g x < 0} ⊆ {x | f x < 0} := by
  obtain ⟨F, hFc, hFs, hFa⟩ := exists_countableSignedProfiles O
  refine ⟨F, hFc, hFs, ?_⟩
  intro f hf t ht
  obtain ⟨g, hgF, hgf, hpos, hneg⟩ := hFa f hf (t / 2) (half_pos ht)
  exact ⟨g, hgF, ⟨t / 2, (half_pos ht).le, half_lt_self ht,
    fun x => (hgf x).le⟩, hpos, hneg⟩

/-- Exact sign containment gives containment of the closed positive support in
any old closed positive carrier. In the wall application the carrier is compact. -/
theorem positiveCarrier_subset_of_sign_subset {X : Type*} [TopologicalSpace X]
    {f g : X → ℝ} {Z : Set X} (hZ : IsClosed Z)
    (hf : {x | 0 < f x} ⊆ Z) (hgf : {x | 0 < g x} ⊆ {x | 0 < f x}) :
    closure {x | 0 < g x} ⊆ Z :=
  closure_minimal (hgf.trans hf) hZ

end PositiveQMetric

#print axioms PositiveQMetric.exists_countableSignedProfiles
#print axioms PositiveQMetric.exists_countableSignedProfiles_with_margin
