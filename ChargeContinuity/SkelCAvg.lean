import NonposCharge.Proofs.S08MeanDer
import NonposCharge.Proofs.S08MeanGau

/-!
# The averaged inequality with measurable integrands, for `StC8`

It is `NonposCharge.Proofs.Mean.avg_ineq` without a topology on `Θ`: `θ ↦ ψ θ x` only measurable, the bound for the gradient only at almost every `x`, for almost every `θ`.
Use `avg_ineq_meas`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal RealInnerProductSpace

namespace ChargeContinuity.SkelC
open NonposCharge NonposCharge.Proofs NonposCharge.Proofs.Mean

variable {N : ℕ} {Θ Q : Type*} [MeasurableSpace Θ] [MeasurableSpace Q]

/-- **Lemma 8.4 for averages.** -/
theorem avg_ineq_ae : ∃ C : ℝ, 0 < C ∧ ∀ {N : ℕ} {Θ Q : Type*} [MeasurableSpace Θ] [MeasurableSpace Q] [TopologicalSpace Θ] [OpensMeasurableSpace Θ]
    (τ : Measure Θ) [IsProbabilityMeasure τ] (ρ : Measure Q) [SigmaFinite ρ] {m : GSpace N → Θ → Q → ℝ}
    (_ : Measurable fun p : (GSpace N × Θ) × Q => m p.1.1 p.1.2 p.2) {B : ℝ} (_ : ∀ x θ q, 0 ≤ m x θ q) (_ : ∀ x θ q, m x θ q ≤ B)
    {Q₀ : Set Q} (_ : MeasurableSet Q₀) (_ : ρ Q₀ ≠ ∞) (_ : ∀ x θ, ∀ q ∉ Q₀, m x θ q = 0) {e : Fin N → Lp ℝ 2 ρ} (_ : Orthonormal ℝ e)
    {ψ : Θ → GSpace N → ℝ} (_ : Continuous (Function.uncurry ψ)) {L : ℝ≥0} (_ : ∀ θ, LipschitzWith L (ψ θ)) {B' : ℝ} (_ : ∀ θ x, |ψ θ x| ≤ B')
    {Λ : ℝ} (_ : 0 ≤ Λ) (_ : ∀ᵐ x ∂(volume : Measure (GSpace N)), ∀ᵐ θ ∂τ, DifferentiableAt ℝ (ψ θ) x → ∀ h, |fderiv ℝ (ψ θ) x h - ∑ i, h i * ∫ q, m x θ q * e i q ∂ρ| ≤ Λ * ‖h‖)
    {φ : GSpace N → ℝ} (_ : Measurable φ) (_ : ∀ x, φ x ∈ Icc (0 : ℝ) 1) {p : ℝ} (_ : ∫ x, φ x ∂(stdGaussian (GSpace N)) = p) (_ : 0 < p)
    {V : ℝ} (_ : 0 ≤ V) (_ : ∫⁻ q, hypInt ((stdGaussian (GSpace N)).prod τ) (fun p : GSpace N × Θ => m p.1 p.2 q) ∂ρ ≤ ENNReal.ofReal V),
    ∫ x, ∫ θ, ψ θ x ∂τ ∂(stdGaussian (GSpace N)) ≤ 1 / p * ∫ x, (∫ θ, ψ θ x ∂τ) * φ x ∂(stdGaussian (GSpace N)) +
      C * Λ * √(Real.log (Real.exp 1 / p)) + √(V / p) := by
  obtain ⟨⟨C, hC, h⟩, -⟩ := gaussian_small_event_average.{0}
  refine ⟨C, hC, fun {N Θ Q} _ _ _ _ τ _ ρ _ m hm B h0 hB Q₀ hQ₀ hρ hs e he ψ hψ L hL B' hb Λ hΛ hgrad φ hφ hφ01 p hp hp0 V hV0 hV => ?_⟩
  set γ := stdGaussian (GSpace N)
  set Z : GSpace N → ℝ := fun x => ∫ θ, ψ θ x ∂τ with hZ
  have hψm : Measurable (Function.uncurry ψ) := hψ.measurable
  have hψx : ∀ x, Measurable fun θ => ψ θ x := fun x => (hψ.comp (Continuous.prodMk_left x)).measurable
  have hψi : ∀ x, Integrable (fun θ => ψ θ x) τ := fun x => Integrable.of_bound (hψx x).aestronglyMeasurable B' (ae_of_all _ fun θ => hb θ x)
  have hZL : LipschitzWith L Z := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [Real.dist_eq, hZ, ← integral_sub (hψi x) (hψi y), ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le (integrable_const (L * dist x y)) (ae_of_all _ fun θ => (hL θ).dist_le_mul x y)).trans ?_
    simp
  set M := avgM τ ρ m e with hM
  have hf : ∀ x, Measurable fun p : Θ × Q => m x p.1 p.2 := fun x => hm.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
  have hI := fun x i => integrable_mul_basis τ ρ (hf x) (h0 x) (hB x) hQ₀ hρ (hs x) (e i)
  have hMi : ∀ x i, M x i = ∫ θ, ∫ q, m x θ q * e i q ∂ρ ∂τ := fun x i => by
    have h1 := integral_integral_swap (f := fun θ q => m x θ q * e i q) (hI x i).1
    rw [h1]
    change ∫ q, (∫ θ, m x θ q ∂τ) * e i q ∂ρ = _
    exact integral_congr_ae (ae_of_all _ fun q => (integral_mul_const _ _).symm)
  have hMm : Measurable M := by
    refine (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.2 fun i => ?_)
    have h1 : Measurable fun p : (GSpace N × Q) × Θ => m p.1.1 p.2 p.1.2 := hm.comp ((measurable_fst.fst.prodMk measurable_snd).prodMk measurable_fst.snd)
    have h2 : Measurable fun p : GSpace N × Q => (∫ θ, m p.1 θ p.2 ∂τ) * e i p.2 :=
      h1.stronglyMeasurable.integral_prod_right'.measurable.mul ((Lp.stronglyMeasurable (e i)).measurable.comp measurable_snd)
    exact h2.stronglyMeasurable.integral_prod_right'.measurable
  have hMb : ∃ b : ℝ, ∀ x, ‖M x‖ ≤ b := by
    refine ⟨√(∑ i, (∫ q, Q₀.indicator (fun _ => B) q * |e i q| ∂ρ) ^ 2), fun x => ?_⟩
    rw [EuclideanSpace.norm_eq]
    refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) ?_ 2)
    rw [hMi, Real.norm_eq_abs]; exact (hI x i).2.2
  -- the gradient of `Z`
  set D : GSpace N → GSpace N := gradient Z with hD
  have hDm : Measurable D := (InnerProductSpace.toDual ℝ (GSpace N)).symm.continuous.measurable.comp (measurable_fderiv ℝ Z)
  set R : GSpace N → GSpace N := {x | ‖D x - M x‖ ≤ Λ}.indicator fun x => D x - M x with hR
  have hRm : Measurable R := (hDm.sub hMm).indicator (measurableSet_le (hDm.sub hMm).norm measurable_const)
  have hRb : ∀ x, ‖R x‖ ≤ Λ := fun x => by
    by_cases hx : x ∈ {x | ‖D x - M x‖ ≤ Λ}
    · rw [hR, indicator_of_mem hx]; exact hx
    · rw [hR, indicator_of_notMem hx, norm_zero]; exact hΛ
  have hae : ∀ᵐ x ∂(volume : Measure (GSpace N)), ∀ᵐ θ ∂τ, DifferentiableAt ℝ (ψ θ) x := by
    have h1 := measurableSet_of_differentiableAt_with_param ℝ hψ
    have h2 : ∀ᵐ θ ∂τ, ∀ᵐ x ∂(volume : Measure (GSpace N)), (θ, x) ∈ {p : Θ × GSpace N | DifferentiableAt ℝ (ψ p.1) p.2} :=
      ae_of_all _ fun θ => (hL θ).ae_differentiableAt
    exact (Measure.ae_ae_comm h1).1 h2
  have hG : ∀ᵐ x ∂(volume : Measure (GSpace N)), HasGradientAt Z (M x + R x) x := by
    filter_upwards [hae, hgrad] with x hx hgx
    have hx' := hx.and hgx
    have h1 := hasFDerivAt_integral_of_dominated_loc_of_lip (𝕜 := ℝ) (μ := τ) (F := fun x θ => ψ θ x) (x₀ := x) (bound := fun _ => (L : ℝ)) (s := univ)
      (F' := fun θ => fderiv ℝ (ψ θ) x) univ_mem (Eventually.of_forall fun y => (hψx y).aestronglyMeasurable) (hψi x)
      ((measurable_fderiv_with_param ℝ hψ).comp measurable_prodMk_right).aestronglyMeasurable
      (ae_of_all _ fun θ => by simpa [lipschitzOnWith_univ] using hL θ) (integrable_const _) (hx.mono fun θ h => h.hasFDerivAt)
    have h2 : HasGradientAt Z (D x) x := h1.2.differentiableAt.hasGradientAt
    have h3 : ∀ v, ⟪D x, v⟫ = ∫ θ, fderiv ℝ (ψ θ) x v ∂τ := fun v => by
      rw [← ContinuousLinearMap.integral_apply h1.1, h1.2.unique (hasGradientAt_iff_hasFDerivAt.1 h2)]; rfl
    have h4 : ∀ v : GSpace N, ⟪M x, v⟫ = ∫ θ, ∑ i, v i * ∫ q, m x θ q * e i q ∂ρ ∂τ := fun v => by
      rw [integral_finsetSum _ fun i _ => ((hI x i).1.integral_prod_left).const_mul _, PiLp.inner_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_const_mul, ← hMi]; simp
    have h5 : ∀ v, |⟪D x - M x, v⟫| ≤ Λ * ‖v‖ := fun v => by
      rw [inner_sub_left, h3, h4, ← integral_sub (h1.1.apply_continuousLinearMap v)
        (integrable_finsetSum _ fun i _ => ((hI x i).1.integral_prod_left).const_mul _), ← Real.norm_eq_abs]
      refine (norm_integral_le_of_norm_le (integrable_const (Λ * ‖v‖)) (hx'.mono fun θ h => h.2 h.1 v)).trans ?_
      simp
    have h6 : ‖D x - M x‖ ≤ Λ := by
      have h7 := (le_abs_self _).trans (h5 (D x - M x))
      rw [real_inner_self_eq_norm_sq, sq] at h7
      by_contra hlt
      push Not at hlt
      exact absurd (le_of_mul_le_mul_right h7 (hΛ.trans_lt hlt)) (not_le.2 hlt)
    rw [hR, indicator_of_mem (show x ∈ {x | ‖D x - M x‖ ≤ Λ} from h6), add_sub_cancel]
    exact h2
  obtain ⟨-, h7⟩ := h N Z φ M R Λ p ⟨L, hZL⟩ hMm hRm hMb hRb hG hφ hφ01 hp hp0
  refine h7.trans (add_le_add le_rfl (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right ?_ hp0.le)))
  exact ENNReal.toReal_le_of_le_ofReal hV0 ((gaussV_le τ ρ hm h0 hB hQ₀ hρ hs he).trans hV)

/-- the same for an integrand which is only measurable in `θ` -/
theorem avg_ineq_meas : ∃ C : ℝ, 0 < C ∧ ∀ {N : ℕ} {Θ Q : Type*} [MeasurableSpace Θ] [MeasurableSpace Q]
    (τ : Measure Θ) [IsProbabilityMeasure τ] (ρ : Measure Q) [SigmaFinite ρ] {m : GSpace N → Θ → Q → ℝ}
    (_ : Measurable fun p : (GSpace N × Θ) × Q => m p.1.1 p.1.2 p.2) {B : ℝ} (_ : ∀ x θ q, 0 ≤ m x θ q) (_ : ∀ x θ q, m x θ q ≤ B)
    {Q₀ : Set Q} (_ : MeasurableSet Q₀) (_ : ρ Q₀ ≠ ∞) (_ : ∀ x θ, ∀ q ∉ Q₀, m x θ q = 0) {e : Fin N → Lp ℝ 2 ρ} (_ : Orthonormal ℝ e)
    {ψ : Θ → GSpace N → ℝ} (_ : ∀ x, Measurable fun θ => ψ θ x) {L : ℝ≥0} (_ : ∀ θ, LipschitzWith L (ψ θ)) {B' : ℝ} (_ : ∀ θ x, |ψ θ x| ≤ B')
    {Λ : ℝ} (_ : 0 ≤ Λ) (_ : ∀ᵐ x ∂(volume : Measure (GSpace N)), ∀ᵐ θ ∂τ, DifferentiableAt ℝ (ψ θ) x → ∀ h, |fderiv ℝ (ψ θ) x h - ∑ i, h i * ∫ q, m x θ q * e i q ∂ρ| ≤ Λ * ‖h‖)
    {φ : GSpace N → ℝ} (_ : Measurable φ) (_ : ∀ x, φ x ∈ Icc (0 : ℝ) 1) {p : ℝ} (_ : ∫ x, φ x ∂(stdGaussian (GSpace N)) = p) (_ : 0 < p)
    {V : ℝ} (_ : 0 ≤ V) (_ : ∫⁻ q, hypInt ((stdGaussian (GSpace N)).prod τ) (fun p : GSpace N × Θ => m p.1 p.2 q) ∂ρ ≤ ENNReal.ofReal V),
    ∫ x, ∫ θ, ψ θ x ∂τ ∂(stdGaussian (GSpace N)) ≤ 1 / p * ∫ x, (∫ θ, ψ θ x ∂τ) * φ x ∂(stdGaussian (GSpace N)) +
      C * Λ * √(Real.log (Real.exp 1 / p)) + √(V / p) := by
  obtain ⟨C, hC, h⟩ := avg_ineq_ae
  refine ⟨C, hC, fun {N Θ Q} _ _ τ _ ρ _ m hm B h0 hB Q₀ hQ₀ hρ hs e he ψ hψ L hL B' hb Λ hΛ hgrad φ hφ hφ01 p hp hp0 V hV0 hV => ?_⟩
  let c : Θ → C(GSpace N, ℝ) := fun θ => ⟨ψ θ, (hL θ).continuous⟩
  have hc : Measurable c := ContinuousMap.measurable_iff_eval.2 hψ
  let t : TopologicalSpace Θ := TopologicalSpace.induced c inferInstance
  have ho : @OpensMeasurableSpace Θ t _ := @OpensMeasurableSpace.mk Θ t _ <| MeasurableSpace.generateFrom_le fun s hs => by
    obtain ⟨u, hu, rfl⟩ := isOpen_induced_iff.1 hs
    exact hc hu.measurableSet
  have h1 : Continuous c := continuous_induced_dom
  exact h τ ρ hm h0 hB hQ₀ hρ hs he (ψ := ψ) ((h1.comp continuous_fst).eval continuous_snd) hL hb hΛ hgrad hφ hφ01 hp hp0 hV0 hV

end ChargeContinuity.SkelC
