import PositiveQMetric.S01.Approximation
import PositiveQMetric.Field.Internal
import PositiveQMetric.Metric.Weighted
import PositiveQMetric.S07.LowerEvents
import HigherDimLQGMetric.Thm13.LocalLFPP
import HigherDimLQGMetric.Metric.WeylBridge

/-!
# The exact prelimit Weyl identity in the shared extended-metric carrier

SV-12.18 and SV-12.21, Proposition 12.18, paper pp. 50–51, text lines
2682–2694, and the weighted prelimit metrics of Proposition 12.16, text lines
2611–2617 ("they apply simultaneously to `w = e^{ξf}` and
`wn = e^{ξ(f∗ρεn)}` for every continuous `f`").

The compact-mollifier LFPP distance of the input `h + f`, constrained to an
open set, is the actual intrinsic distance of the positive continuous
weighting `e^{ξ (f∗ρ_ε)}` of the global LFPP metric of `h`, taken in V-0's
`ExtMetric` carrier. A constant normalizer is a further constant weight.
The proof transports the proved `HigherDimLQGMetric` identity
`l8_fieldLfppMetric_eq_weyl` along the exact isometry between the two type
synonyms carrying the same LFPP distance.

Also proved: `f∗ρ_ε → f` uniformly on compact sets, using only the compact
support and unit mass of the fixed mollifier.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ENNReal NNReal

namespace PositiveQMetric

open HigherDimLQGMetric LQGMetric.MetricGeometry

/-- Weighted Stieltjes lengths are invariant under an isometric change of
the carrier, with the weight pulled back. -/
theorem weightedLength_comp_isometry {X Y : Type*} [PseudoEMetricSpace X]
    [PseudoEMetricSpace Y] (e : X → Y) (he : ∀ a b, edist (e a) (e b) = edist a b)
    (w : Y → ℝ) (P : ℝ → X) (a b : ℝ) :
    HigherDimLQGMetric.weightedLength w (e ∘ P) a b = HigherDimLQGMetric.weightedLength (w ∘ e) P a b := by
  unfold HigherDimLQGMetric.weightedLength
  congr 1
  funext u v
  congr 1
  unfold LQGMetric.MetricGeometry.curveLength eVariationOn
  simp only [Function.comp_apply, he]

/-- `weylDistOn` is invariant under an isometric bijection of carriers. -/
theorem weylDistOn_image_isometry {X Y : Type*} [PseudoEMetricSpace X]
    [PseudoEMetricSpace Y] (e : X ≃ Y) (he : ∀ a b, edist (e a) (e b) = edist a b)
    (w : Y → ℝ) (S : Set X) (x y : X) :
    weylDistOn w (e '' S) (e x) (e y) = weylDistOn (w ∘ e) S x y := by
  have hiso : Isometry e := he
  have hsymm : ∀ a b, edist (e.symm a) (e.symm b) = edist a b := by
    intro a b
    rw [← he, e.apply_symm_apply, e.apply_symm_apply]
  have hiso' : Isometry e.symm := hsymm
  apply le_antisymm
  · refine le_iInf fun P => le_iInf fun hPc => le_iInf fun hP0 => le_iInf fun hP1 =>
      le_iInf fun hPS => ?_
    calc weylDistOn w (e '' S) (e x) (e y) ≤ HigherDimLQGMetric.weightedLength w (e ∘ P) 0 1 :=
          weylDistOn_le (hiso.continuous.comp_continuousOn hPc)
            (by simp only [Function.comp_apply, hP0]) (by simp only [Function.comp_apply, hP1])
            (fun t ht => ⟨P t, hPS ht, rfl⟩)
      _ = HigherDimLQGMetric.weightedLength (w ∘ e) P 0 1 := weightedLength_comp_isometry e he w P 0 1
  · refine le_iInf fun Q => le_iInf fun hQc => le_iInf fun hQ0 => le_iInf fun hQ1 =>
      le_iInf fun hQS => ?_
    have hPS : MapsTo (e.symm ∘ Q) (Icc 0 1) S := by
      intro t ht
      obtain ⟨s, hs, hse⟩ := hQS ht
      simp only [Function.comp_apply, ← hse, Equiv.symm_apply_apply]
      exact hs
    calc weylDistOn (w ∘ e) S x y ≤ HigherDimLQGMetric.weightedLength (w ∘ e) (e.symm ∘ Q) 0 1 :=
          weylDistOn_le (hiso'.continuous.comp_continuousOn hQc)
            (by simp only [Function.comp_apply, hQ0, Equiv.symm_apply_apply])
            (by simp only [Function.comp_apply, hQ1, Equiv.symm_apply_apply]) hPS
      _ = HigherDimLQGMetric.weightedLength w (e ∘ (e.symm ∘ Q)) 0 1 :=
          (weightedLength_comp_isometry e he w (e.symm ∘ Q) 0 1).symm
      _ = HigherDimLQGMetric.weightedLength w Q 0 1 := by
          congr 1
          funext t
          simp only [Function.comp_apply, Equiv.apply_symm_apply]

/-- The mollification of `h + f` splits as the mollification of `h` plus
the actual convolution `f∗ρ_ε` of the continuous perturbation. -/
theorem mollify_addFun {d : ℕ} (ρ : Mollifier d) (ε : Scale) (h : Distribution d)
    (f : C(Space d, ℝ)) (x : Space d) :
    mollify ρ ε (addFun h f) x = mollify ρ ε h x + mollify ρ ε (ofCont f) x := rfl

/-- The continuous function `f∗ρ_ε` as a continuous map. -/
def perturbationMollified {d : ℕ} (ρ : Mollifier d) (ε : Scale) (f : C(Space d, ℝ)) :
    C(Space d, ℝ) :=
  mollifiedField ρ ε (ofCont f)

/-- `f∗ρ_ε → f` uniformly on every compact set as `ε → 0`, for every
continuous `f`, without any growth condition on `f`. -/
theorem tendstoUniformlyOn_perturbationMollified {d : ℕ} (ρ : Mollifier d)
    (f : C(Space d, ℝ)) (ε : ℕ → Scale) (hε : Tendsto (fun n => (ε n).1) atTop (𝓝 0))
    {K : Set (Space d)} (hK : IsCompact K) :
    TendstoUniformlyOn (fun n => (perturbationMollified ρ (ε n) f : Space d → ℝ))
      f atTop K := by
  obtain ⟨Rρ, hRρpos, hRbound⟩ := ρ.1.hasCompactSupport.isCompact.isBounded.exists_pos_norm_le
  have hSupport : ∀ z, Rρ + 1 ≤ ‖z‖ → ρ.1 z = 0 := by
    intro z hz
    by_contra hne
    have := hRbound z (subset_tsupport _ hne)
    linarith
  let K' := cthickening 1 K
  have hK' : IsCompact K' := hK.cthickening
  have huc : UniformContinuousOn f K' := hK'.uniformContinuousOn_of_continuous f.continuous.continuousOn
  rw [Metric.tendstoUniformlyOn_iff]
  intro η hη
  obtain ⟨δ, hδ, hδf⟩ := Metric.uniformContinuousOn_iff.mp huc (η / 2) (half_pos hη)
  have hevent : ∀ᶠ n in atTop, (Rρ + 1) * (ε n).1 < min δ 1 := by
    have hlim : Tendsto (fun n => (Rρ + 1) * (ε n).1) atTop (𝓝 0) := by
      simpa only [mul_zero] using hε.const_mul (Rρ + 1)
    exact hlim.eventually (gt_mem_nhds (lt_min hδ one_pos))
  filter_upwards [hevent] with n hn x hx
  have hb : |perturbationMollified ρ (ε n) f x - f x| ≤ η / 2 := by
    apply S07.mollified_ofCont_deviation_le ρ (ε n) f x
    intro y hy
    have hxy := S07.norm_sub_lt_of_mollifierTest_ne_zero ρ (ε n) hSupport hy
    have hdist : dist x y < min δ 1 := by
      rw [dist_eq_norm]; exact hxy.trans hn
    have hxK' : x ∈ K' := self_subset_cthickening K hx
    have hyK' : y ∈ K' := by
      apply mem_cthickening_of_dist_le y x 1 K hx
      rw [dist_comm]
      exact (hdist.trans_le (min_le_right _ _)).le
    have := hδf y hyK' x hxK' (by rw [dist_comm]; exact hdist.trans_le (min_le_left _ _))
    rw [Real.dist_eq] at this
    exact this.le
  rw [dist_comm, Real.dist_eq]
  exact hb.trans_lt (half_lt_self hη)

/-- The ambient identity is continuous on the global LFPP extended metric:
it is the same distance as the continuous LFPP metric. -/
theorem continuous_approximation_val {d : ℕ} (ξ : ℝ) (ρ : Mollifier d) (ε : Scale)
    (h : Distribution d) : Continuous (approximationLSCMetric ξ ρ ε h).toExtMetric.val := by
  let E := (approximationLSCMetric ξ ρ ε h).toExtMetric
  let L := lfppMetric ξ ρ ε h
  have hiso : Isometry (fun a : E.Space => L.pt (E.val a)) := by
    intro a b
    exact lfppMetric_edist ξ ρ ε h (E.val a) (E.val b)
  exact L.continuous_unpt.comp hiso.continuous

/-- Continuity of the pulled-back weight `e^{ξ (f∗ρ_ε)}` on the LFPP carrier. -/
theorem continuous_approximation_weight {d : ℕ} (ξ : ℝ) (ρ : Mollifier d) (ε : Scale)
    (h : Distribution d) (w : Space d → ℝ) (hw : Continuous w) :
    Continuous (w ∘ (approximationLSCMetric ξ ρ ε h).toExtMetric.val) :=
  hw.comp (continuous_approximation_val ξ ρ ε h)

/-- **Prelimit Weyl identity.** The intrinsic distance in `V` of the
`e^{ξ (f∗ρ_ε)}`-weighting of the global LFPP metric of `h` is the literal
constrained LFPP distance of the input `h + f`. -/
theorem approximation_weighted_internal_eq_lfppDistanceIn {d : ℕ} (ξ : ℝ)
    (ρ : Mollifier d) (ε : Scale) (h : Distribution d) (f : C(Space d, ℝ))
    {V : Set (Space d)} (hV : IsOpen V) (x y : V) :
    ((approximationLSCMetric ξ ρ ε h).toExtMetric.weighted
        (fun z => Real.exp (ξ * perturbationMollified ρ ε f z))
        (continuous_approximation_weight ξ ρ ε h _
          (Real.continuous_exp.comp (continuous_const.mul
            (perturbationMollified ρ ε f).continuous)))
        (fun _ => Real.exp_pos _)).internal V (x, y) =
      lfppDistanceIn ξ ρ ε (addFun h f) V x y := by
  let E := (approximationLSCMetric ξ ρ ε h).toExtMetric
  let L := lfppMetric ξ ρ ε h
  let ψ := perturbationMollified ρ ε f
  rw [ExtMetric.internal_weighted]
  let e : E.Space ≃ L.Space :=
    { toFun := fun a => L.pt (E.val a)
      invFun := fun b => E.pt (L.unpt b)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have he : ∀ a b, edist (e a) (e b) = edist a b := by
    intro a b
    exact lfppMetric_edist ξ ρ ε h (E.val a) (E.val b)
  have hstep1 : E.weightedDistOn (fun z => Real.exp (ξ * ψ z)) V (x, y) =
      weylDistOn (L.weylWeight ξ ψ) (L.pt '' V) (L.pt x) (L.pt y) := by
    unfold ExtMetric.weightedDistOn
    have h1 := weylDistOn_image_isometry e he (L.weylWeight ξ ψ) (E.pt '' V)
      (E.pt (x, y).1) (E.pt (x, y).2)
    have himg : e '' (E.pt '' V) = L.pt '' V := by
      ext z
      constructor
      · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
        exact ⟨u, hu, rfl⟩
      · rintro ⟨u, hu, rfl⟩
        exact ⟨E.pt u, ⟨u, hu, rfl⟩, rfl⟩
    rw [himg] at h1
    exact h1.symm
  have hL : L.IsLength := lfppMetric_isLength ξ ρ ε h
  have hstep2 : weylDistOn (L.weylWeight ξ ψ) (L.pt '' V) (L.pt x) (L.pt y) =
      (fieldLfppMetric ξ (mollifiedField ρ ε h + ψ)).internal V x y := by
    rw [← weylMetric_internal_eq_weylDistOn hL hV]
    have hsum : mollifiedField ρ ε h + ψ - mollifiedField ρ ε h = ψ := by
      ext z
      simp only [ContinuousMap.sub_apply, ContinuousMap.add_apply]
      ring
    rw [l8_fieldLfppMetric_eq_weyl ξ (mollifiedField ρ ε h) (mollifiedField ρ ε h + ψ)]
    simp only [hsum]
    rfl
  rw [hstep1, hstep2, ← weightedDistanceIn_eq_internal ξ _ hV]
  rfl

/-- Constant positive weights multiply actual intrinsic distances of a
length metric. -/
theorem ExtMetric.internal_weighted_const {α : Type*} (D : ExtMetric α)
    {c : ℝ} (hc : 0 < c) (U : Set α) (x y : U) :
    (D.weighted (fun _ => c) continuous_const (fun _ => hc)).internal U (x, y) =
      ENNReal.ofReal c * D.internal U (x, y) := by
  rw [ExtMetric.internal_weighted, ExtMetric.weightedDistOn_const D U hc x y]

/-- Equal weights give equal weighted metrics, irrespective of the proofs. -/
theorem ExtMetric.weighted_congr {α : Type*} (D : ExtMetric α) {w v : α → ℝ}
    (hwv : w = v) (hw : Continuous (w ∘ D.val)) (hv : Continuous (v ∘ D.val))
    (hpw : ∀ x, 0 < w x) (hpv : ∀ x, 0 < v x) :
    D.weighted w hw hpw = D.weighted v hv hpv := by
  subst hwv
  rfl

/-- The normalized global prelimit metric `c · D_h^ε` in V-0's carrier,
with the constant positive normalizer `c = a_ε⁻¹`. -/
def normalizedApproximation {d : ℕ} (ξ : ℝ) (ρ : Mollifier d) (ε : Scale)
    (c : Scale) (h : Distribution d) : ExtMetric (Space d) :=
  (approximationLSCMetric ξ ρ ε h).toExtMetric.weighted (fun _ => c.1⁻¹)
    continuous_const (fun _ => inv_pos.mpr c.2)

theorem continuous_normalizedApproximation_val {d : ℕ} (ξ : ℝ) (ρ : Mollifier d)
    (ε c : Scale) (h : Distribution d) :
    Continuous (normalizedApproximation ξ ρ ε c h).val :=
  (continuous_approximation_val ξ ρ ε h).comp
    ((approximationLSCMetric ξ ρ ε h).toExtMetric.continuous_from_weighted _
      continuous_const (fun _ => inv_pos.mpr c.2))

/-- The normalized prelimit metric is a length metric. -/
theorem normalizedApproximation_isLength {d : ℕ} (ξ : ℝ) (ρ : Mollifier d)
    (ε c : Scale) (h : Distribution d) :
    (normalizedApproximation ξ ρ ε c h).IsLength :=
  (approximationLSCMetric ξ ρ ε h).toExtMetric.weighted_isLength _ _ _

/-- Normalized global distances are `a_ε⁻¹ D_h^ε`, including both endpoints
everywhere: these are the literal distances `normalizedLFPP` of (1.7). -/
theorem normalizedApproximation_apply {d : ℕ} (ξ : ℝ) (ρ : Mollifier d)
    (ε c : Scale) (h : Distribution d) (x y : Space d) :
    normalizedApproximation ξ ρ ε c h (x, y) =
      ENNReal.ofReal c.1⁻¹ * lfppDistance ξ ρ ε h x y := by
  let E := (approximationLSCMetric ξ ρ ε h).toExtMetric
  have h1 := ExtMetric.internal_weighted_const E (inv_pos.mpr c.2) univ
    ⟨x, mem_univ x⟩ ⟨y, mem_univ y⟩
  have h2 := ExtMetric.internal_univ (normalizedApproximation ξ ρ ε c h)
    (normalizedApproximation_isLength ξ ρ ε c h) x y
  have h3 := ExtMetric.internal_univ E (approximationLSCMetric_isLength ξ ρ ε h) x y
  rw [← h2]
  exact h1.trans (by rw [h3]; rfl)

/-- **Normalized prelimit Weyl identity**, the form consumed by SV-12.21:
the intrinsic distance in an open `V` of the `e^{ξ (f∗ρ_ε)}`-weighting of the
normalized prelimit metric of `h` is `a_ε⁻¹ D^ε_{h+f}(·,·;V)`. -/
theorem normalizedApproximation_weighted_internal {d : ℕ} (ξ : ℝ)
    (ρ : Mollifier d) (ε c : Scale) (h : Distribution d) (f : C(Space d, ℝ))
    {V : Set (Space d)} (hV : IsOpen V) (x y : V) :
    ((normalizedApproximation ξ ρ ε c h).weighted
        (fun z => Real.exp (ξ * perturbationMollified ρ ε f z))
        ((Real.continuous_exp.comp (continuous_const.mul
            (perturbationMollified ρ ε f).continuous)).comp
          (continuous_normalizedApproximation_val ξ ρ ε c h))
        (fun _ => Real.exp_pos _)).internal V (x, y) =
      ENNReal.ofReal c.1⁻¹ * lfppDistanceIn ξ ρ ε (addFun h f) V x y := by
  let E := (approximationLSCMetric ξ ρ ε h).toExtMetric
  let w : Space d → ℝ := fun z => Real.exp (ξ * perturbationMollified ρ ε f z)
  have hwc : Continuous w := Real.continuous_exp.comp (continuous_const.mul
    (perturbationMollified ρ ε f).continuous)
  have hcpos : 0 < c.1⁻¹ := inv_pos.mpr c.2
  have hcomp1 := E.weighted_comp (fun _ => c.1⁻¹) w continuous_const
    (continuous_approximation_weight ξ ρ ε h w hwc) (fun _ => hcpos) (fun _ => Real.exp_pos _)
  have hcomp2 := E.weighted_comp w (fun _ => c.1⁻¹)
    (continuous_approximation_weight ξ ρ ε h w hwc) continuous_const
    (fun _ => Real.exp_pos _) (fun _ => hcpos)
  have hfun : (fun z => w z * c.1⁻¹) = (fun z => c.1⁻¹ * w z) := funext fun z => mul_comm _ _
  change ((E.weighted (fun _ => c.1⁻¹) continuous_const (fun _ => hcpos)).weighted w _ _).internal
    V (x, y) = _
  rw [hcomp1, E.weighted_congr hfun _ ((continuous_const).mul
      (continuous_approximation_weight ξ ρ ε h w hwc))
      _ (fun z => mul_pos hcpos (Real.exp_pos _)), ← hcomp2,
    ExtMetric.internal_weighted_const _ hcpos,
    approximation_weighted_internal_eq_lfppDistanceIn ξ ρ ε h f hV x y]

end PositiveQMetric

#print axioms PositiveQMetric.weylDistOn_image_isometry
#print axioms PositiveQMetric.tendstoUniformlyOn_perturbationMollified
#print axioms PositiveQMetric.approximation_weighted_internal_eq_lfppDistanceIn
#print axioms PositiveQMetric.normalizedApproximation_apply
#print axioms PositiveQMetric.normalizedApproximation_weighted_internal
